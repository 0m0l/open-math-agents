import OMAStatements.S_mo_495576
import Mathlib

namespace OMA.Aux_mo_495576

noncomputable def f (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 1

noncomputable def J : OMA.S_mo_495576.Jet ℝ := fun k x =>
  f x • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ

def A : Set ℝ := Set.Iic 0 ∪ {1}

lemma J_zero (x : ℝ) (v : Fin 0 → ℝ) : J 0 x v = f x := by
  simp [J]

lemma f_of_le {x : ℝ} (hx : x ≤ 1 / 2) : f x = 0 := if_pos hx

lemma f_of_gt {x : ℝ} (hx : 1 / 2 < x) : f x = 1 := if_neg (not_le.mpr hx)

end OMA.Aux_mo_495576

open OMA.Aux_mo_495576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576.main) := by
  intro hmain
  have h1 : ∀ k ≤ 0, ∀ x ∈ A, ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → ℝ), J k x (v ∘ σ) = J k x v := by
    intro k hk x _ σ v
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Subsingleton.elim (v ∘ σ) v]
  have h2 : ∀ k ≤ 0, ∀ x ∈ A, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ h : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ, ContDiffOn ℝ ⊤ h U ∧ Set.EqOn h (J k) (A ∩ U) := by
    intro k hk x hx
    have hk0 : k = 0 := by omega
    subst hk0
    rcases hx with hx | hx
    · refine ⟨Set.Iio (1 / 2), isOpen_Iio, ?_, fun _ => J 0 x, contDiffOn_const, ?_⟩
      · show x < 1 / 2
        linarith [show x ≤ 0 from hx]
      · intro y hy
        show J 0 x = J 0 y
        simp only [J, f_of_le (show x ≤ 1 / 2 by linarith [show x ≤ 0 from hx]),
          f_of_le (le_of_lt (show y < 1 / 2 from hy.2))]
    · have hx1 : x = 1 := hx
      refine ⟨Set.Ioi (1 / 2), isOpen_Ioi, ?_, fun _ => J 0 x, contDiffOn_const, ?_⟩
      · show 1 / 2 < x
        rw [hx1]; norm_num
      · intro y hy
        show J 0 x = J 0 y
        simp only [J, f_of_gt (show 1 / 2 < x by rw [hx1]; norm_num),
          f_of_gt (show 1 / 2 < y from hy.2)]
  have h3 : OMA.S_mo_495576.TaylorCompatible J 0 A := by
    intro K _ k hk ε hε
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro x hx y hy _ hxy v _
    have hfe : f x = f y := by
      rcases hx.1 with hx' | hx' <;> rcases hy.1 with hy' | hy'
      · rw [f_of_le (by linarith [show x ≤ 0 from hx']),
          f_of_le (by linarith [show y ≤ 0 from hy'])]
      · exfalso
        have : y = 1 := hy'
        rw [Real.dist_eq, this] at hxy
        have := (abs_lt.mp hxy).1
        linarith [show x ≤ 0 from hx']
      · exfalso
        have : x = 1 := hx'
        rw [Real.dist_eq, this] at hxy
        have := (abs_lt.mp hxy).2
        linarith [show y ≤ 0 from hy']
      · rw [show x = 1 from hx', show y = 1 from hy']
    simp [J_zero, hfe, le_of_lt hε]

  obtain ⟨g, hg, hgJ⟩ := hmain ℝ 0 A J (isClosed_Iic.union isClosed_singleton) h1 h2 h3
  have hval : ∀ x ∈ A, g x = f x := by
    intro x hx
    have h := congrArg (fun L => L (fun i : Fin 0 => (0 : ℝ))) (hgJ 0 le_rfl hx)
    simpa [J_zero] using h
  have han : AnalyticOnNhd ℝ g Set.univ := hg.analyticOnNhd
  have hev : g =ᶠ[nhds (-1 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
    rw [hval y (Or.inl (Set.mem_Iic.mpr (le_of_lt hy))), f_of_le (by linarith [show y < 0 from hy])]
    rfl
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hev (Set.mem_univ (1 : ℝ))
  rw [hval 1 (Or.inr rfl), f_of_gt (by norm_num)] at h0
  exact one_ne_zero h0

