import OMAReductions.R_mo_507347_R1
import Mathlib

/-!
# Reduce complete Hermite positivity to the two outer bounded lobes and the exterior
The cutoff a is the third-largest positive zero of H_(2k). For k >= 4 there are
exactly two positive zeros above a; only |x| > a contributes to the remaining
Gaussian moment germ. Its constant coefficient remains one. The compact
correction consists of the discarded moments of order at least two. Nonnegativity
of this analytic correction yields G <= F. Only one direction of comparison is
claimed; H3 is a sufficient remaining condition, not an equivalence.

H1 isolates the complete first index k=3, including arguments outside convergence.
H2 is the uniform analytic comparison, and H3 is the remaining signed exterior
problem, not a claim that it has been solved. The k=3 theorem and uniform compact
moment comparison were developed before this reduction. The earlier reduction R1,
which compares convergent and divergent arguments, remains independent.
-/
namespace OMA.R_mo_507347_R1_H2_R2
open Real Filter Topology MeasureTheory ProbabilityTheory Set

/-- The first open index is strictly positive on the whole nonnegative axis. -/
def H1 : Prop :=
  ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term 3 n t) →
       F t=1+2*(3:ℝ)*∑' n,OMA.S_mo_507347.term 3 n t) → ∀ t:ℝ, 0≤t → 0<F t

/-- Subtracting the entire inner-lobe correction can only lower a continuation. -/
def H2 : Prop :=
  ∀ k:ℕ, 4≤k → ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term k n t) →
       F t=1+2*(k:ℝ)*∑' n,OMA.S_mo_507347.term k n t) →
    ∃ a:ℝ, 0<a ∧ OMA.S_mo_507347.H (2*k) a=0 ∧
      (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) ∧
      ∃ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) ∧ (∀ t:ℝ, 0≤t → G t≤F t) ∧
        (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ))

/-- Only the Gaussian tail beyond the third-largest positive root remains. -/
def H3 : Prop :=
  ∀ k:ℕ, 4≤k → ∀ a:ℝ, 0<a → OMA.S_mo_507347.H (2*k) a=0 →
    (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) →
    ∀ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) →
      (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ)) →
      ∀ t:ℝ, (1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ)≤t → 0≤G t

theorem main : H1 → H2 → H3 → OMA.R_mo_507347_R1.H2 := by
  intro cubic inner outer k hk F ha he t ht
  have t0:0≤t := (show 0≤(1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ) by positivity).trans ht
  by_cases kt:k=3
  · subst k;exact (cubic F ha he t t0).le
  · have k4:4≤k:=by omega
    obtain ⟨a,ap,az,rt,G,ga,covered,near⟩:=inner k k4 F ha he
    exact (outer k k4 a ap az rt G ga near t ht).trans (covered t t0)
end OMA.R_mo_507347_R1_H2_R2
