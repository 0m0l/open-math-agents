import OMAStatements.S_arxiv_2106_03174
import Mathlib

/-!
Use a large even power K of the simple random walk in the nonamenable case.
For its resolvent G at norm K plus a small constant times x^8, take h to be
the diagonal of G^2 and b the sixteenth root of one plus the fourth power sum
of a column. A signed count of three paths gives the first differential
inequality, while resolvent differentiation and interpolation give the second.
The scale estimate and transfer to the coefficients are scalar.
For spectral radius one see the discussion after Conjecture 1.1 in
arXiv 2106.03174. This route treats trees and graphs with cycles together.
-/

namespace OMA.R_arxiv_2106_03174_R2
open OMA.S_arxiv_2106_03174 Filter

/-- A coupled differential inequality implies uniform edge decay. -/
def H1 : Prop := ∀ (C : ℝ) (h b : ℝ → ℝ), 1 ≤ C →
    AntitoneOn b (Set.Ioc 0 2) →
    (∀ x ∈ Set.Ioc (0:ℝ) 2, 0 < h x ∧ 1 ≤ b x ∧
       (x ≤ 1 → h x ≤ C * h (2*x)) ∧
       ∃ d e : ℝ, HasDerivAt (fun t => 1 / h t ^ 2) d x ∧ HasDerivAt b e x ∧
       x^7 ≤ C * b x ^ 8 * d ∧ e^4 * b x ^ 12 ≤ C * (x^4 * h x)^3) →
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Set.Ioc (0:ℝ) 1, x^4 * h x ≤ D

/-- Conversion at the reciprocal time scale. -/
def H2 : Prop := ∀ (r C D : ℝ) (p : ℕ → ℝ) (h : ℝ → ℝ),
    1 ≤ C → 0 < D → (∀ x ∈ Set.Ioc (0:ℝ) 1, x^4 * h x ≤ D) →
    (∀ᶠ n : ℕ in atTop, ∃ x ∈ Set.Ioc (0:ℝ) 1, (n:ℝ) * x^8 = 1 ∧
      |p n| * (n:ℝ)^2 ≤ |r|^n * (C * h x)) →
    Asymptotics.IsBigO atTop p (fun n : ℕ => r^n * (n:ℝ)^((-3:ℝ)/2))

/-- The nonamenable resolvent estimates, including the signed moment inequality. -/
def H3 : Prop := ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, Summable (retProb G v) →
    specRad G v < 1 →
    ∃ (C : ℝ) (h b : ℝ → ℝ), 1 ≤ C ∧ AntitoneOn b (Set.Ioc 0 2) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 2, 0 < h x ∧ 1 ≤ b x ∧
       (x ≤ 1 → h x ≤ C * h (2*x)) ∧
       ∃ d e : ℝ, HasDerivAt (fun t => 1 / h t ^ 2) d x ∧ HasDerivAt b e x ∧
       x^7 ≤ C * b x ^ 8 * d ∧ e^4 * b x ^ 12 ≤ C * (x^4 * h x)^3) ∧
    (∀ᶠ n : ℕ in atTop, ∃ x ∈ Set.Ioc (0:ℝ) 1, (n:ℝ) * x^8 = 1 ∧
      |retProb G v n| * (n:ℝ)^2 ≤ |specRad G v|^n * (C * h x))

/-- The known spectral radius one case. -/
def H4 : Prop := ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, Summable (retProb G v) →
    1 ≤ specRad G v →
    Asymptotics.IsBigO atTop (retProb G v)
      (fun n : ℕ => specRad G v ^ n * (n:ℝ)^((-3:ℝ)/2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2106_03174.main := by
  intro system transfer green amen V G hc hf ht v hs
  rcases lt_or_ge (specRad G v) 1 with h|h
  · obtain ⟨C,f,b,hC,hb,hd,hn⟩ := green V G hc hf ht v hs h
    obtain ⟨D,hD,hu⟩ := system C f b hC hb hd
    exact transfer _ C D _ f hC hD hu hn
  · exact amen V G hc hf ht v hs h

end OMA.R_arxiv_2106_03174_R2
