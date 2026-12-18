import OMAStatements.S_mo_339809
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.MetricSpace.Basic

open OMA.S_mo_339809

theorem OMA.solution : type_of% @OMA.S_mo_339809.main := by
  intro X _ K₁ K₂ r₁ r₂ hp₁ hp₂ hs₁ hs₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only
    rw [hp₁ x y ((le_max_left r₁ r₂).trans_lt hxy),
        hp₂ x y ((le_max_right r₁ r₂).trans_lt hxy), add_zero]
  · constructor
    · intro x
      refine ((hs₁.1 x).union (hs₂.1 x)).subset fun y hy => ?_
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hy ⊢
      by_contra h
      push Not at h
      exact hy (by rw [h.1, h.2, add_zero])
    · intro y
      refine ((hs₁.2 y).union (hs₂.2 y)).subset fun x hx => ?_
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
      by_contra h
      push Not at h
      exact hx (by rw [h.1, h.2, add_zero])
  · intro x z hxz
    unfold kMul
    rw [show (fun y : X => K₁ x y * K₂ y z) = (fun _ => 0) from funext fun y => by
      have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      by_cases h1 : r₁ < dist x y
      · rw [hp₁ x y h1, zero_mul]
      · have h2 : r₂ < dist y z := by linarith
        rw [hp₂ y z h2, mul_zero], tsum_zero]
  · constructor
    · intro x
      refine ((hs₁.1 x).biUnion fun y _ => hs₂.1 y).subset fun z hz => ?_
      simp only [Set.mem_ofPred_eq, kMul] at hz
      have hex : ∃ y : X, K₁ x y * K₂ y z ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (by rw [show (fun y : X => K₁ x y * K₂ y z) = (fun _ => 0) from funext h, tsum_zero])
      obtain ⟨y, hy⟩ := hex
      exact Set.mem_biUnion (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)
    · intro z
      refine ((hs₂.2 z).biUnion fun y _ => hs₁.2 y).subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, kMul] at hx
      have hex : ∃ y : X, K₁ x y * K₂ y z ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (by rw [show (fun y : X => K₁ x y * K₂ y z) = (fun _ => 0) from funext h, tsum_zero])
      obtain ⟨y, hy⟩ := hex
      exact Set.mem_biUnion (right_ne_zero_of_mul hy) (left_ne_zero_of_mul hy)
  · intro x y hxy
    unfold kAdj
    rw [dist_comm] at hxy
    rw [hp₁ y x hxy, star_zero]
  · constructor
    · intro x
      refine (hs₁.2 x).subset fun y hy => ?_
      simp only [Set.mem_ofPred_eq, kAdj] at hy ⊢
      intro h0
      exact hy (by rw [h0, star_zero])
    · intro y
      refine (hs₁.1 y).subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, kAdj] at hx ⊢
      intro h0
      exact hx (by rw [h0, star_zero])
  · ext x z
    simp only [kAdj, kMul]
    have hfin : (Function.support fun y : X => K₁ z y * K₂ y x).Finite := by
      refine (hs₁.1 z).subset fun y hy => ?_
      exact left_ne_zero_of_mul hy
    have hfin' : (Function.support fun y : X => star (K₂ y x) * star (K₁ z y)).Finite := by
      refine (hs₁.1 z).subset fun y hy => ?_
      intro h0
      apply hy
      dsimp only
      rw [h0, star_zero, mul_zero]
    rw [tsum_eq_sum (s := hfin.toFinset) fun y hy => by
      by_contra h; exact hy (hfin.mem_toFinset.mpr h)]
    rw [tsum_eq_sum (s := hfin.toFinset) fun y hy => by
      have h0 : K₁ z y * K₂ y x = 0 := by
        by_contra h; exact hy (hfin.mem_toFinset.mpr h)
      rw [← star_mul, h0, star_zero]]
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul]
  · ext x y
    simp only [kAdj, star_star]
