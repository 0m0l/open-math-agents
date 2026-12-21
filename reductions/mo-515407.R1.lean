import OMAStatements.S_mo_515407

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_515407_R1

open scoped BigOperators
open OMA.S_mo_515407 (RealCoordinates ComplexCoordinates HasType thickenedHalf)

/-- Positive diagonal quadratic polynomials admit exact affine-square decompositions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (RealCoordinates n)), 2 ≤ n → (0 : RealCoordinates n) ∈ K →
    ∀ (ε : ℝ), 0 < ε → ∀ (a b : RealCoordinates n) (c : ℝ),
      (∀ i, 0 < a i) →
      (∀ x : RealCoordinates n, 0 ≤ c + ∑ i, (a i * (x i)^2 + b i * x i)) →
      ∃ g : Fin (n + 1) → ComplexCoordinates n → ℂ,
        (∀ j, HasType (thickenedHalf K ε) (g j)) ∧
        ∀ z : ComplexCoordinates n,
          (c : ℂ) + ∑ i, ((a i : ℂ) * (z i)^2 + (b i : ℂ) * z i) =
            ∑ j, g j z * star (g j (fun i => star (z i)))

/-- The remaining case excludes the positive diagonal quadratic polynomials. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (RealCoordinates n),
    K.Nonempty → IsCompact K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
    ∀ F : ComplexCoordinates n → ℂ, HasType K F →
    (∀ x : RealCoordinates n, let y := F (fun i => (x i : ℂ)); 0 ≤ y.re ∧ y.im = 0) →
    (¬ ∃ (a b : RealCoordinates n) (c : ℝ), (∀ i, 0 < a i) ∧
      ∀ z : ComplexCoordinates n,
        F z = (c : ℂ) + ∑ i, ((a i : ℂ) * (z i)^2 + (b i : ℂ) * z i)) →
    ∀ ε : ℝ, 0 < ε → ∀ S : Set (ComplexCoordinates n), IsCompact S →
    ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (g : Fin m → ComplexCoordinates n → ℂ),
      (∀ j, HasType (thickenedHalf K ε) (g j)) ∧
      ∀ z ∈ S, ‖F z - ∑ j, g j z * star (g j (fun i => star (z i)))‖ < δ

private lemma zero_mem_of_symm {n : ℕ} {K : Set (RealCoordinates n)}
    (hne : K.Nonempty) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K) :
    (0 : RealCoordinates n) ∈ K := by
  obtain ⟨x, hx⟩ := hne
  have h := hc hx (hs x hx) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_515407.main := by
  classical
  intro h1 h2 n hn K hne hcomp hconv hsym F hF hpos ε hε S hS δ hδ
  by_cases hq : ∃ (a b : RealCoordinates n) (c : ℝ), (∀ i, 0 < a i) ∧
    ∀ z : ComplexCoordinates n,
      F z = (c : ℂ) + ∑ i, ((a i : ℂ) * (z i)^2 + (b i : ℂ) * z i)
  · obtain ⟨a, b, c, ha, hpoly⟩ := hq
    have hp (x : RealCoordinates n) : 0 ≤ c + ∑ i, (a i * (x i)^2 + b i * x i) := by
      have he := hpoly (fun i => (x i : ℂ))
      have hr := (hpos x).1
      rw [he] at hr
      exact_mod_cast (show 0 ≤ ((↑(c + ∑ i, (a i * (x i)^2 + b i * x i)) : ℂ)).re by
        push_cast
        exact hr)
    obtain ⟨g, hg, heq⟩ := h1 n K hn (zero_mem_of_symm hne hconv hsym) ε hε a b c ha hp
    refine ⟨n + 1, g, hg, fun z _ => ?_⟩
    rw [hpoly z, heq z, sub_self, norm_zero]
    exact hδ
  · exact h2 n hn K hne hcomp hconv hsym F hF hpos hq ε hε S hS δ hδ

end OMA.R_mo_515407_R1
