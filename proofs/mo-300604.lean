import OMAStatements.S_mo_300604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300604.main := by
  intro d hd h
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ) (by
    rw [LinearMap.ker_eq_bot]; exact (algebraMap ℚ ℝ).injective)
  have hφ1 : φ 1 = 1 := by
    have := congrArg (fun L => L (1 : ℚ)) hφ
    simpa using this
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hs2gt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  let g : ℝ → ℝ := fun x => (φ (Real.sqrt 2 * x) : ℝ) - Real.sqrt 2 * (φ x : ℝ)
  have hadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    simp only [g, mul_add, map_add]
    push_cast
    ring
  have hsub : ∀ x y, g (x - y) = g x - g y := by
    intro x y
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    linarith
  have hneg : ∀ x, g (-x) = - g x := by
    intro x
    have h0 := hsub x x
    have h1 := hsub 0 x
    simp only [sub_self, zero_sub] at h0 h1
    rw [h1, h0]; ring
  have hmul : ∀ x, g ((2 + Real.sqrt 2) * x) = (2 - Real.sqrt 2) * g x := by
    intro x
    have e1 : Real.sqrt 2 * ((2 + Real.sqrt 2) * x)
        = (Real.sqrt 2 * x + Real.sqrt 2 * x) + (x + x) := by
      have : Real.sqrt 2 * ((2 + Real.sqrt 2) * x)
          = 2 * (Real.sqrt 2 * x) + (Real.sqrt 2 * Real.sqrt 2) * x := by ring
      rw [this, hs2]; ring
    have e2 : (2 + Real.sqrt 2) * x = (x + x) + Real.sqrt 2 * x := by ring
    simp only [g]
    rw [e1, e2]
    simp only [map_add]
    push_cast
    linear_combination (-(φ x : ℝ)) * hs2
  have hg1 : g 1 ≠ 0 := by
    intro h0
    simp only [g, mul_one, hφ1] at h0
    have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
    apply hirr
    refine ⟨φ (Real.sqrt 2), ?_⟩
    push_cast at h0
    linarith
  let i₀ : Fin d := ⟨0, hd⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he0 : e i₀ = 1 := by simp [e]
  have hne : ‖e‖ = 1 := by simp [e]
  let c : EuclideanSpace ℝ (Fin d) → Fin 2 := fun x => if 0 < g (x i₀) then 1 else 0
  have hc1 : ∀ x, 0 < g (x i₀) → c x = 1 := fun x hx => by simp [c, hx]
  have hc0 : ∀ x, ¬ 0 < g (x i₀) → c x = 0 := fun x hx => by simp [c, hx]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnonmono : ∃ x y, c x ≠ c y := by
    refine ⟨e, -e, ?_⟩
    have hme : (-e) i₀ = -1 := by simp [e]
    rcases lt_or_gt_of_ne hg1 with hlt | hgt
    · rw [hc0 e (by rw [he0]; linarith), hc1 (-e) (by rw [hme, hneg]; linarith)]
      exact h10.symm
    · rw [hc1 e (by rw [he0]; exact hgt), hc0 (-e) (by rw [hme, hneg]; linarith)]
      exact h10
  set t : ℝ := 2 + Real.sqrt 2 with ht
  have hnotin : t • e ∉ convexHull ℝ
      (((({0, e} : Finset (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Finset.coe_pair, convexHull_pair]
    rintro ⟨a, b, ha, hb, hab, habe⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i₀) habe
    simp [he0] at this
    linarith
  obtain ⟨f, hf, hmono, hdiff⟩ := h 2 c hnonmono {0, e} (t • e) hnotin
  have hkey : f (t • e) = f 0 + t • (f e - f 0) := by
    rcases hf with ⟨a, ha, b, hab⟩ | hiso
    · rw [hab, hab, hab]
      simp only [smul_zero, zero_add, add_sub_cancel_right]
      rw [smul_comm, add_comm]
    · have hu : ‖f e - f 0‖ = 1 := by
        rw [← dist_eq_norm, hiso.dist_eq, dist_eq_norm, sub_zero, hne]
      have hw : ‖f (t • e) - f 0‖ = t := by
        rw [← dist_eq_norm, hiso.dist_eq, dist_eq_norm, sub_zero, norm_smul, hne, mul_one,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hwu : ‖(f (t • e) - f 0) - (f e - f 0)‖ = t - 1 := by
        have : (f (t • e) - f 0) - (f e - f 0) = f (t • e) - f e := by abel
        rw [this, ← dist_eq_norm, hiso.dist_eq, dist_eq_norm]
        have : t • e - e = (t - 1) • e := by rw [sub_smul, one_smul]
        rw [this, norm_smul, hne, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h1 := norm_sub_sq_real (f (t • e) - f 0) (f e - f 0)
      have h2 := norm_sub_sq_real (f (t • e) - f 0) (t • (f e - f 0))
      rw [inner_smul_right, norm_smul, hu, hw, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < t)] at h2
      rw [hu, hw, hwu] at h1
      have h3 : ‖f (t • e) - f 0 - t • (f e - f 0)‖ ^ 2 = 0 := by
        rw [h2]; nlinarith
      have h4 : f (t • e) - f 0 - t • (f e - f 0) = 0 := by
        rwa [sq_eq_zero_iff, norm_eq_zero] at h3
      have h5 : f (t • e) = f 0 + t • (f e - f 0) := by
        rw [sub_sub, sub_eq_zero] at h4
        exact h4
      exact h5
  have hcoord : g ((f (t • e)) i₀) =
      (1 - (2 - Real.sqrt 2)) * g ((f 0) i₀) + (2 - Real.sqrt 2) * g ((f e) i₀) := by
    rw [hkey]
    have : (f 0 + t • (f e - f 0)) i₀ = (f 0) i₀ + t * ((f e) i₀ - (f 0) i₀) := by
      simp
    rw [this, hadd, hmul, hsub]
    ring
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ ({0, e} : Finset (EuclideanSpace ℝ (Fin d))) := by
    simp
  have heS : e ∈ ({0, e} : Finset (EuclideanSpace ℝ (Fin d))) := by
    simp
  have hm := hmono 0 h0S e heS
  have hd0 := hdiff 0 h0S
  by_cases hpos : 0 < g ((f 0) i₀)
  · have hc := hc1 _ hpos
    have hpos' : 0 < g ((f e) i₀) := by
      by_contra hcon
      rw [hc, hc0 _ hcon] at hm
      exact h10 hm
    have : 0 < g ((f (t • e)) i₀) := by
      rw [hcoord]
      have h1 : 0 < (1 - (2 - Real.sqrt 2)) * g ((f 0) i₀) := mul_pos (by linarith) hpos
      have h2 : 0 < (2 - Real.sqrt 2) * g ((f e) i₀) := mul_pos (by linarith) hpos'
      linarith
    exact hd0 (by rw [hc1 _ this, hc])
  · have hc := hc0 _ hpos
    have hpos' : ¬ 0 < g ((f e) i₀) := by
      intro hcon
      rw [hc, hc1 _ hcon] at hm
      exact h10 hm.symm
    have : ¬ 0 < g ((f (t • e)) i₀) := by
      rw [hcoord]
      have h1 : (1 - (2 - Real.sqrt 2)) * g ((f 0) i₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hpos)
      have h2 : (2 - Real.sqrt 2) * g ((f e) i₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hpos')
      linarith
    exact hd0 (by rw [hc0 _ this, hc])
