import OMAReductions.R_wpc_kalai_3d_conjecture_R1
import Mathlib

/-!
Reduction of `wpc-kalai-3d-conjecture.R1.H2` (Kalai's `3^d` conjecture for origin-centered
centrally symmetric polytopes in dimension `d ≥ 5`) by proving unconditionally that any
origin-centered full-dimensional polytope `convexHull ℝ S` in `ℝ^d` satisfies `d + 1 ≤ S.card`
(its generating set `S` spans `ℝ^d` and cannot be linearly independent because `-s ∈ convexHull S`),
then splitting the smallest open dimension `d = 5` (`H1`) from `6 ≤ d` (`H2`).
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1

open OMA.S_wpc_kalai_3d_conjecture

private lemma span_eq_top_of_interior_nonempty {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) :
    Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (S : Set _)
  have hsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (M : Set _) :=
    convexHull_min Submodule.subset_span M.convex
  obtain ⟨y, hy⟩ := hint
  have hyM : y ∈ interior (M : Set (EuclideanSpace ℝ (Fin d))) := interior_mono hsub hy
  obtain ⟨r, hrpos, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior y hyM
  have hball : Metric.ball y r ⊆ (M : Set (EuclideanSpace ℝ (Fin d))) := hball0.trans interior_subset
  rw [eq_top_iff]
  intro z _
  by_cases hz : z = 0
  · rw [hz]; exact M.zero_mem
  · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ := r / (2 * ‖z‖)
    have htpos : 0 < t := by positivity
    have hdist : dist (y + t • z) y < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
      dsimp [t]
      field_simp
      linarith
    have hytz : y + t • z ∈ M := hball (Metric.mem_ball.mpr hdist)
    have hy_in : y ∈ M := hball (Metric.mem_ball_self hrpos)
    have htz : t • z ∈ M := by
      have := M.sub_mem hytz hy_in
      simpa using this
    have hz_eq : z = t⁻¹ • (t • z) := by
      rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hz_eq]
    exact M.smul_mem t⁻¹ htz

private lemma dim_add_one_le_card {d : ℕ} (hd : 1 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty)
    (hcent : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    d + 1 ≤ S.card := by
  have htop := span_eq_top_of_interior_nonempty S hint
  have hdim_le : d ≤ S.card := by
    have hfin := finrank_span_le_card (R := ℝ) (s := (S : Set (EuclideanSpace ℝ (Fin d))))
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin
    simpa using hfin
  by_contra hlt
  have hEq : S.card = d := by omega
  have hli : LinearIndependent ℝ (fun x : S => (x : EuclideanSpace ℝ (Fin d))) := by
    have hrange : Set.range (fun x : S => (x : EuclideanSpace ℝ (Fin d))) = (S : Set _) := by
      ext z; simp
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun x : S => (x : EuclideanSpace ℝ (Fin d))))) =
        Fintype.card S := by
      rw [hrange, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe, hEq]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hfin.symm
  have hex_s : ∃ s₀ : S, (s₀ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    have hpos : 0 < Fintype.card S := by rw [Fintype.card_coe, hEq]; omega
    obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨s₀, hli.ne_zero s₀⟩
  obtain ⟨s₀, _⟩ := hex_s
  have hs₀_mem : (s₀ : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) (Finset.mem_coe.mpr s₀.2)
  have hneg_mem : -(s₀ : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S : Set _) := hcent _ hs₀_mem
  rw [Finset.convexHull_eq] at hneg_mem
  obtain ⟨w, hw_nonneg, hw_sum, hcomb⟩ := hneg_mem
  have hsum : ∑ x : S, (w x.1 + if x = s₀ then 1 else 0) • (x : EuclideanSpace ℝ (Fin d)) = 0 := by
    have h1 : ∑ x : S, w x.1 • (x : EuclideanSpace ℝ (Fin d)) = -(s₀ : EuclideanSpace ℝ (Fin d)) := by
      have hattach : (∑ x : S, w x.1 • (x : EuclideanSpace ℝ (Fin d))) = ∑ x ∈ S, w x • x := by
        simpa [Finset.univ_eq_attach] using Finset.sum_attach S (fun y => w y • y)
      rw [hattach]
      simpa [Finset.centerMass, hw_sum] using hcomb
    calc
      ∑ x : S, (w x.1 + if x = s₀ then 1 else 0) • (x : EuclideanSpace ℝ (Fin d))
          = (∑ x : S, w x.1 • (x : EuclideanSpace ℝ (Fin d))) +
            ∑ x : S, (if x = s₀ then (1 : ℝ) else 0) • (x : EuclideanSpace ℝ (Fin d)) := by
              simp [add_smul, Finset.sum_add_distrib]
      _ = -(s₀ : EuclideanSpace ℝ (Fin d)) + (s₀ : EuclideanSpace ℝ (Fin d)) := by
              rw [h1]
              simp
      _ = 0 := neg_add_cancel _
  have hzero := Fintype.linearIndependent_iff.mp hli
    (fun x : S => w x.1 + if x = s₀ then (1 : ℝ) else 0) hsum s₀
  simp only [ite_true] at hzero
  have hw0 : 0 ≤ w s₀.1 := hw_nonneg s₀.1 s₀.2
  linarith

/-- Smallest open dimension `d = 5` for Kalai's `3^d` conjecture (origin-centered, `6 ≤ S.card`). -/
def H1 : Prop :=
  ∀ (S : Finset (EuclideanSpace ℝ (Fin 5))),
    6 ≤ S.card →
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 5))))).Nonempty →
    (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 5))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 5)))) →
    (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 5))))).Finite →
    243 ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 5))))).ncard

/-- Higher dimensions `6 ≤ d` for Kalai's `3^d` conjecture (origin-centered, `d + 1 ≤ S.card`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ S.card →
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1.H2 := by
  intro h1 h2 d hd5 S hint hcent hfin
  have hcard := dim_add_one_le_card (by omega) S hint hcent
  rcases eq_or_lt_of_le hd5 with rfl | hd6
  · exact h1 S hcard hint hcent hfin
  · exact h2 d hd6 S hcard hint hcent hfin

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1
