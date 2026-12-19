import OMAStatements.S_mo_439337
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_mo_439337

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro γ γ' c _hc hper hderiv
  have hγcont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  ext p
  change (∃ t : ℝ, dist p (γ t) ≤ c ∧ inner ℝ (p - γ t) (γ' t) = 0) ↔
    (∃ t : ℝ, dist p (γ t) ≤ c)
  constructor
  · rintro ⟨t, ht, _hinner⟩
    exact ⟨t, ht⟩
  · rintro ⟨t0, ht0⟩
    let f : ℝ → ℝ := fun t => dist p (γ t)
    have hfcont : Continuous f := continuous_const.dist hγcont
    have hcomp : IsCompact (Set.Icc t0 (t0 + 1)) := isCompact_Icc
    have hne : (Set.Icc t0 (t0 + 1)).Nonempty :=
      ⟨t0, by constructor <;> linarith⟩
    obtain ⟨u, _hu_mem, hu_minOn⟩ :=
      hcomp.exists_isMinOn hne hfcont.continuousOn
    have hshift_int : ∀ (n : ℤ) (s : ℝ), γ (s + (n : ℝ)) = γ s := by
      intro n
      induction n using Int.induction_on with
      | zero =>
          intro s
          simp
      | succ n ih =>
          intro s
          push_cast at ih ⊢
          calc
            γ (s + ((n : ℝ) + 1)) = γ (s + (n : ℝ)) := by
              have h := hper (s + (n : ℝ))
              have harg : (s + (n : ℝ)) + 1 = s + ((n : ℝ) + 1) := by ring
              rw [harg] at h
              exact h
            _ = γ s := ih s
      | pred n ih =>
          intro s
          push_cast at ih ⊢
          calc
            γ (s + (-(n : ℝ) - 1)) = γ (s + (-(n : ℝ))) := by
              have h := hper (s + (-(n : ℝ) - 1))
              have harg : (s + (-(n : ℝ) - 1)) + 1 = s + (-(n : ℝ)) := by ring
              rw [harg] at h
              exact h.symm
            _ = γ s := ih s
    have hrep (s : ℝ) : ∃ z ∈ Set.Icc t0 (t0 + 1), γ z = γ s := by
      let m : ℤ := ⌊s - t0⌋
      let z : ℝ := s - (m : ℝ)
      have h1 : (m : ℝ) ≤ s - t0 := by
        dsimp [m]
        exact Int.floor_le (s - t0)
      have h2 : s - t0 < (m : ℝ) + 1 := by
        dsimp [m]
        exact Int.lt_floor_add_one (s - t0)
      have hz_ge : t0 ≤ z := by
        dsimp [z]
        linarith
      have hz_le : z ≤ t0 + 1 := by
        dsimp [z]
        linarith
      refine ⟨z, ⟨hz_ge, hz_le⟩, ?_⟩
      have hshift := hshift_int m z
      have hzadd : z + (m : ℝ) = s := by
        dsimp [z]
        ring
      rw [hzadd] at hshift
      exact hshift.symm
    have hu_min : ∀ v : ℝ, f u ≤ f v := by
      intro v
      obtain ⟨z, hz_mem, hz_eq⟩ := hrep v
      have hzu : f u ≤ f z := hu_minOn hz_mem
      calc
        f u ≤ f z := hzu
        _ = f v := by simp [f, hz_eq]
    have huc : dist p (γ u) ≤ c := by
      have h : f u ≤ f t0 := hu_min t0
      have ht0' : f t0 ≤ c := by simpa [f] using ht0
      simpa [f] using h.trans ht0'
    have hF_global (s : ℝ) : ‖p - γ u‖ ^ 2 ≤ ‖p - γ s‖ ^ 2 := by
      have hdist : dist p (γ u) ≤ dist p (γ s) := by
        simpa [f] using hu_min s
      have h0 : 0 ≤ dist p (γ u) := dist_nonneg
      have hsq := mul_self_le_mul_self h0 hdist
      simpa [pow_two, dist_eq_norm] using hsq
    have hF_local : IsLocalMin (fun r => ‖p - γ r‖ ^ 2) u :=
      Filter.Eventually.of_forall hF_global
    have hsub : HasDerivAt (fun r => p - γ r) (-(γ' u)) u := by
      simpa using (hderiv u).const_sub p
    have hFder : HasDerivAt (fun r => ‖p - γ r‖ ^ 2)
        (2 * inner ℝ (p - γ u) (-(γ' u))) u := by
      simpa using hsub.norm_sq
    have hzero : 2 * inner ℝ (p - γ u) (-(γ' u)) = 0 :=
      hF_local.hasDerivAt_eq_zero hFder
    have hinner_neg : inner ℝ (p - γ u) (-(γ' u)) = 0 := by
      nlinarith
    have hinner : inner ℝ (p - γ u) (γ' u) = 0 := by
      have hneg : - inner ℝ (p - γ u) (γ' u) = 0 := by
        simpa using hinner_neg
      linarith
    exact ⟨u, huc, hinner⟩
