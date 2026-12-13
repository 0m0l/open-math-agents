import OMAStatements.S_arxiv_2609_07551
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open OMA.S_arxiv_2609_07551
open Set Metric
open scoped ContDiff InnerProductSpace

namespace OMA.R_arxiv_2609_07551_R1

/-- The spherical cubic amplitude is constant. Its zero branch is the zero field. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (K : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, CubicSymmetric (K x)) → MidpointInvariant Ω K →
    (∀ x ∈ Ω, K x = 0) ∨ ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ω,
      sSup ((fun z : Space d ↦ inner ℝ (K x z z) z) '' closedBall 0 1) = a

/-- A positive constant-amplitude field admits a nonzero fixed orthogonal summand locally
inside each neighborhood. The summand is an ideal for the pointwise product. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (K : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, CubicSymmetric (K x)) → MidpointInvariant Ω K →
    ∀ a : ℝ, 0 < a →
    (∀ x ∈ Ω, sSup ((fun z : Space d ↦ inner ℝ (K x z z) z) '' closedBall 0 1) = a) →
    ∀ x ∈ Ω, ∀ r > (0 : ℝ), ∃ p ∈ Ω, p ∈ ball x r ∧
      ∃ s > (0 : ℝ), ball p s ⊆ Ω ∧ ∃ D : Submodule ℝ (Space d), D ≠ ⊥ ∧
        ∀ y ∈ ball p s, ∀ z ∈ D, fderiv ℝ K y z = 0 ∧
          (∀ l v : Space d, (fderiv ℝ K y l) z v = 0) ∧
          ∀ v : Space d, K y z v ∈ D

/-- A fixed orthogonal summand can be removed while preserving midpoint invariance.
A constant complementary tensor forces stationarity of the original field at the center. -/
def H3 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (K : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ K Ω → (∀ x ∈ Ω, CubicSymmetric (K x)) →
    MidpointInvariant Ω K → ∀ p ∈ Ω, ∀ s > (0 : ℝ), ball p s ⊆ Ω →
    ∀ D : Submodule ℝ (Space d), D ≠ ⊥ →
    (∀ y ∈ ball p s, ∀ z ∈ D, fderiv ℝ K y z = 0 ∧
      (∀ l v : Space d, (fderiv ℝ K y l) z v = 0) ∧ ∀ v : Space d, K y z v ∈ D) →
    ∃ m < d, m = Module.finrank ℝ Dᗮ ∧ ∃ L : Space m → ConnectionTensor m,
      ContDiffOn ℝ ∞ L (ball 0 s) ∧ (∀ w ∈ ball 0 s, CubicSymmetric (L w)) ∧
      MidpointInvariant (ball 0 s) L ∧
      ((∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, L y = L z) → fderiv ℝ K p = 0)

private theorem constant_of_dense_zero_derivative {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set V} {F : V → W} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ContDiffOn ℝ 1 F Ω)
    (hdense : ∀ x ∈ Ω, ∀ r > (0 : ℝ), ∃ y ∈ Ω, y ∈ ball x r ∧ fderiv ℝ F y = 0) :
    ∃ c, ∀ x ∈ Ω, F x = c := by
  apply hΩ.exists_is_const_of_fderiv_eq_zero hconn (hF.differentiableOn (by norm_num))
  intro x hx
  change fderiv ℝ F x = 0
  by_contra hne
  have hc := hF.continuousOn_fderiv_of_isOpen hΩ (le_refl 1) x hx
  obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp hc _ (norm_pos_iff.mpr hne)
  obtain ⟨y, hy, hball, hzero⟩ := hdense x hx r hr
  have h := hclose hy (mem_ball.mp hball)
  simp [hzero] at h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_07551.main := by
  intro amplitude fixed project d
  induction d using Nat.strong_induction_on with
  | h d smaller =>
    intro Ω K openΩ connectedΩ smoothK symmetric complementary
    rcases amplitude d Ω K openΩ connectedΩ smoothK symmetric complementary with allZero | ⟨a, ha, height⟩
    · intro x hx y hy
      exact (allZero x hx).trans (allZero y hy).symm
    · have smoothOne : ContDiffOn ℝ 1 K Ω :=
        smoothK.of_le (by
          first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _
                | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤)
                | simp)
      have stationary : ∀ x ∈ Ω, ∀ r > (0 : ℝ),
          ∃ y ∈ Ω, y ∈ ball x r ∧ fderiv ℝ K y = 0 := by
        intro x hx r hr
        obtain ⟨p, hp, near, s, hs, sub, D, nonzero, block⟩ :=
          fixed d Ω K openΩ connectedΩ smoothK symmetric complementary a ha height x hx r hr
        obtain ⟨m, hm, _, L, smoothL, symmetricL, midpointL, transfer⟩ :=
          project d Ω K openΩ smoothK symmetric complementary p hp s hs sub D nonzero block
        have conn : IsConnected (ball (0 : Space m) s) :=
          ⟨⟨0, mem_ball_self hs⟩, (convex_ball (0 : Space m) s).isPreconnected⟩
        exact ⟨p, hp, near, transfer (smaller m hm _ L isOpen_ball conn smoothL symmetricL midpointL)⟩
      obtain ⟨c, hc⟩ := constant_of_dense_zero_derivative openΩ connectedΩ.isPreconnected smoothOne stationary
      intro x hx y hy
      exact (hc x hx).trans (hc y hy).symm

end OMA.R_arxiv_2609_07551_R1
