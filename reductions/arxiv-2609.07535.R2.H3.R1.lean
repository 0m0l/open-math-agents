import OMAReductions.R_arxiv_2609_07535_R2
import Mathlib

/-!
Only Gram data for finitely many vectors are needed at each input.
Use real Euclidean spaces to record the real parts of the inner
products, also for vectors in complex Hilbert spaces.
-/
namespace OMA.R_arxiv_2609_07535_R2_H3_R1
open OMA.S_arxiv_2609_07535
open scoped RealInnerProductSpace

/-- Split the vacuum vector into degree zero, degrees two and three
and two contributions in the remaining center degrees. -/
def H1 : Prop :=
  ∀ (P x t : ℝ) (a b c d : EuclideanSpace ℝ (Fin 4)),
    ⟪a,b⟫ = 0 → ⟪a+b,c+d⟫ = 0 → ‖a‖ = P →
    ‖b‖^2 ≤ P*(1-P-t^2) → ‖c‖ ≤ x*t/2 → ‖d‖ ≤ 1-P →
    ‖a+b+(c+d)‖^2 ≤ P^2 + P*(1-P-t^2) + (x*t/2 + (1-P))^2

/-- Assemble the six spacetime products of the ground, even high
and odd parts, using the odd quadratic and the two projected bounds. -/
def H2 : Prop :=
  ∀ (x y o : ℝ) (a b c d f g : EuclideanSpace ℝ (Fin 6)),
    let E := x^2 • a + (2*x) • b + c
    let T := x • d + f
    0 ≤ x → ⟪E+g,T⟫ = 0 →
    4*‖d‖^2 + 2*⟪a,g⟫ ≤ 1.49*o →
    ⟪d,f⟫ ≤ 0.135*y*o → ⟪b,g⟫ ≤ 0.174*y*o →
    ⟪c,g⟫ ≤ ‖f‖^2 → ‖f‖^2 ≤ 0.55*y^2*o →
    ‖E+g+(2:ℝ) • T‖^2 ≤
      ‖E‖^2 + ‖g‖^2 + o * (1.49*x^2 + 1.776*x*y + 3.30*y^2)

/-- Existence of the two systems of Gram data with the uniform
operator estimates. Capital letters denote the vacuum vectors. -/
def H3 : Prop :=
  ∃ J : Data → ℝ,
    (∀ u v : Data, ‖u‖ = 1 → ‖v‖ = 1 → objective u ≤ objective v → J u ≤ J v) ∧
    (∃ h : Data, ‖h‖ = 1 ∧ 1.00594 ≤ J h) ∧
    ∀ u : Data, ‖u‖ = 1 →
    ∃ (v w : Data) (P e o x y t : ℝ) (A B C D : EuclideanSpace ℝ (Fin 4))
      (a b c d f g : EuclideanSpace ℝ (Fin 6)),
      let p := ‖A+B+(C+D)‖^2
      let E := x^2 • a + (2*x) • b + c
      let T := x • d + f
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ 0 ≤ x ∧ 0 ≤ o ∧ e+o = 1 ∧ x^2 = P ∧ P+y^2 = e ∧
      J u + 0.17 * (1-p) ≤ 1.01310 ∧ p ≤ 2*P ∧
      ⟪A,B⟫ = 0 ∧ ⟪A+B,C+D⟫ = 0 ∧ ‖A‖ = P ∧
      ‖B‖^2 ≤ P*(1-P-t^2) ∧ ‖C‖ ≤ x*t/2 ∧ ‖D‖ ≤ 1-P ∧
      ⟪E+g,T⟫ = 0 ∧ 4*‖d‖^2 + 2*⟪a,g⟫ ≤ 1.49*o ∧
      ⟪d,f⟫ ≤ 0.135*y*o ∧ ⟪b,g⟫ ≤ 0.174*y*o ∧
      ⟪c,g⟫ ≤ ‖f‖^2 ∧ ‖f‖^2 ≤ 0.55*y^2*o ∧
      J u = ‖E+g+(2:ℝ) • T‖^2 ∧ e^2*J v = ‖E‖^2 ∧ o^2*J w = ‖g‖^2 ∧
      (o = 0 → EvenUpToTranslationAndModulation u)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_07535_R2.H3 := by
  intro vac mix data
  obtain ⟨J,ord,trial,rep⟩ := data
  refine ⟨J,ord,trial,?_⟩
  intro u hu
  obtain ⟨v,w,P,e,o,x,y,t,A,B,C,D,a,b,c,d,f,g,
    hv,hw,x0,o0,mass,hx,hy,dual,coh,orth,split,hA,hB,hC,hD,
    odd,gap,pr,ps,cauchy,bound,tot,ee,oo,even⟩ := rep u hu
  refine ⟨v,w,‖A+B+(C+D)‖^2,P,e,o,x,y,t,hv,hw,dual,coh,
    vac P x t A B C D orth split hA hB hC hD,o0,mass,hx,hy,?_,even⟩
  rw [tot,ee,oo,← hx]
  exact mix x y o a b c d f g x0 odd gap pr ps cauchy bound

end OMA.R_arxiv_2609_07535_R2_H3_R1
