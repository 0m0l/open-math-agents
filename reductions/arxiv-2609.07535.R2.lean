import OMAStatements.S_arxiv_2609_07535
import Mathlib

/-!
Use coordinates at a largest coherent coefficient. The relative vacuum
mass first localizes the input. A quantitative gap in the odd sector then
excludes any odd mass by comparison with the two parity components.
-/

namespace OMA.R_arxiv_2609_07535_R2

open OMA.S_arxiv_2609_07535

/-- Coherent localization from a penalized quartic bound.
The high component t begins in Hermite degree four. -/
def H1 : Prop :=
  ∀ M p P x t : ℝ, 1.00594 ≤ M → M + 0.17 * (1-p) ≤ 1.01310 →
    x^2 = P → p ≤ 2*P →
    p ≤ P^2 + P * (1-P-t^2) + (x*t/2 + (1-P))^2 →
    0.955 < P

/-- Parity comparison, with e and o the squared masses. -/
def H2 : Prop :=
  ∀ M P e o x y A B : ℝ, 1.00594 ≤ M → 0.955 < P →
    0 ≤ o → e+o = 1 → x^2 = P → P+y^2 = e → A ≤ M → B ≤ M →
    M ≤ e^2*A + o^2*B + o * (1.49*P + 1.776*x*y + 3.30*y^2) →
    o = 0

/-- The uniform estimates for arbitrary unit inputs. The ordering is
independent of the choice of a common normalization for the quartic.
The competitors v and w are the normalized parity components when
nonzero. No extremality assumption is imposed on the input. -/
def H3 : Prop :=
  ∃ J : Data → ℝ,
    (∀ u v : Data, ‖u‖ = 1 → ‖v‖ = 1 → objective u ≤ objective v → J u ≤ J v) ∧
    (∃ g : Data, ‖g‖ = 1 ∧ 1.00594 ≤ J g) ∧
    ∀ u : Data, ‖u‖ = 1 →
    ∃ (v w : Data) (p P e o x y t : ℝ),
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      J u + 0.17 * (1-p) ≤ 1.01310 ∧ p ≤ 2*P ∧
      p ≤ P^2 + P * (1-P-t^2) + (x*t/2 + (1-P))^2 ∧
      0 ≤ o ∧ e+o = 1 ∧ x^2 = P ∧ P+y^2 = e ∧
      J u ≤ e^2*J v + o^2*J w + o * (1.49*P + 1.776*x*y + 3.30*y^2) ∧
      (o = 0 → EvenUpToTranslationAndModulation u)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_07535.main := by
  intro loc gap estimates u hu hm
  obtain ⟨J, compare, ⟨g, hg, trial⟩, split⟩ := estimates
  obtain ⟨v,w,p,P,e,o,x,y,t,hv,hw,dual,hp,vac,ho,mass,hx,hy,mix,even⟩ := split u hu
  have lower := trial.trans (compare g u hg hu (hm g hg))
  have center := loc (J u) p P x t lower dual hx hp vac
  exact even (gap (J u) P e o x y (J v) (J w) lower center ho mass hx hy
    (compare v u hv hu (hm v hv)) (compare w u hw hu (hm w hw)) mix)

end OMA.R_arxiv_2609_07535_R2
