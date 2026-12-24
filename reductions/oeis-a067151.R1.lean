import OMAStatements.S_oeis_a067151
import Mathlib

/-!
# Count quadrilaterals by charging faces of degree at least five
Credit: @Zihanbubu
Sources: OEIS A067151 and Poonen--Rubinstein (arXiv:math/9508209)
for the region and intersection counts. Their results do not by
themselves give the weighted tail in H4.
-/

namespace OMA.R_oeis_a067151_R1
open OMA.S_oeis_a067151 Filter Topology Finset

/-- Euler incidence accounting for the actual components. -/
def H1 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let d := fun R : Set (ℝ × ℝ) => ((closure R).extremePoints ℝ).ncard
  let V := fun n => (⋃ R ∈ F n, (closure R).extremePoints ℝ).ncard
  ∀ᶠ n : ℕ in atTop, (F n).Finite ∧ (∀ R ∈ F n, 3 ≤ d R) ∧
    (∑ᶠ R ∈ F n, (d R : ℝ)) + n + 2 = 2 * ((V n : ℝ) + (F n).ncard)

/-- Region asymptotic. -/
def H2 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  Tendsto (fun n : ℕ => ((F n).ncard : ℝ) / (n:ℝ)^4) atTop (𝓝 (1/24))

/-- Vertex asymptotic, including the boundary vertices. -/
def H3 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let V := fun n => (⋃ R ∈ F n, (closure R).extremePoints ℝ).ncard
  Tendsto (fun n : ℕ => (V n : ℝ) / (n:ℝ)^4) atTop (𝓝 (1/24))

/-- Count only cells with at least five sides, weighted by degree minus three. -/
def H4 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let d := fun R : Set (ℝ × ℝ) => ((closure R).extremePoints ℝ).ncard
  let w := fun R : Set (ℝ × ℝ) => if 5 ≤ d R then (d R : ℝ) - 3 else 0
  Tendsto (fun n : ℕ => (∑ᶠ R ∈ F n, w R) / (n:ℝ)^4) atTop (𝓝 (5/192))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a067151.main := by
  classical
  intro h₁ h₂ h₃ h₄
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let d := fun R : Set (ℝ × ℝ) => ((closure R).extremePoints ℝ).ncard
  let V := fun n => (⋃ R ∈ F n, (closure R).extremePoints ℝ).ncard
  let w := fun R : Set (ℝ × ℝ) => if 5 ≤ d R then (d R : ℝ) - 3 else 0
  have hf : Tendsto (fun n : ℕ => ((F n).ncard : ℝ) / (n:ℝ)^4) atTop (𝓝 (1/24)) := h₂
  have hv : Tendsto (fun n : ℕ => (V n : ℝ) / (n:ℝ)^4) atTop (𝓝 (1/24)) := h₃
  have hw : Tendsto (fun n : ℕ => (∑ᶠ R ∈ F n, w R) / (n:ℝ)^4) atTop (𝓝 (5/192)) := h₄
  have edge : Tendsto (fun n : ℕ => ((n:ℝ) + 2) / (n:ℝ)^4) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have a : Tendsto (fun n : ℕ => (1 : ℝ)/(n:ℝ)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hn)
    have b : Tendsto (fun n : ℕ => (2 : ℝ)/(n:ℝ)^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hn)
    have h := a.add b
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn'
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  have total := (((hv.const_mul 2).sub hf).sub edge).sub hw
  rw [show (2:ℝ)*(1/24)-1/24-0-5/192 = 1/64 by norm_num] at total
  refine total.congr' ?_
  change ∀ᶠ n : ℕ in atTop, (F n).Finite ∧ (∀ R ∈ F n, 3 ≤ d R) ∧
    (∑ᶠ R ∈ F n, (d R : ℝ)) + n + 2 = 2 * ((V n : ℝ) + (F n).ncard) at h₁
  filter_upwards [h₁] with n hn
  obtain ⟨fin,deg,inc⟩ := hn
  let S := fin.toFinset
  have hs (R) : R ∈ S ↔ R ∈ F n := fin.mem_toFinset
  have eqQ : quadrilateralCount n = (S.filter fun R => d R = 4).card := by
    rw [← Set.ncard_coe_finset]
    unfold quadrilateralCount
    congr 1
    ext R
    rw [Finset.mem_coe, Finset.mem_filter, hs]
    rfl
  have eqF : (F n).ncard = S.card := by
    rw [← Set.ncard_coe_finset, show (S : Set (Set (ℝ × ℝ))) = F n from fin.coe_toFinset]
  have eqD : (∑ R ∈ S, (d R : ℝ)) =
      3 * (S.card : ℝ) + (quadrilateralCount n : ℝ) + ∑ R ∈ S, w R := by
    have each : (∑ R ∈ S, (d R : ℝ)) =
        ∑ R ∈ S, ((3:ℝ) + (if d R = 4 then (1:ℝ) else 0) + w R) := by
      refine sum_congr rfl (fun R hR => ?_)
      have h := deg R ((hs R).mp hR)
      rcases (show d R = 3 ∨ d R = 4 ∨ 5 ≤ d R by omega) with e|e|e
      · norm_num [w,e]
      · norm_num [w,e]
      · simp only [w, if_neg (by omega : d R ≠ 4), if_pos e]
        ring
    rw [each, sum_add_distrib, sum_add_distrib, ← sum_filter, eqQ]
    simp [mul_comm]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, eqF] at inc
  have key : (quadrilateralCount n : ℝ) =
      2 * (V n : ℝ) - ((F n).ncard : ℝ) - ((n:ℝ) + 2) - ∑ᶠ R ∈ F n, w R := by
    rw [eqF, finsum_mem_eq_finite_toFinset_sum _ fin]
    linarith
  rw [key]
  ring

end OMA.R_oeis_a067151_R1
