import OMAReductions.R_arxiv_1912_00614_R1
import Mathlib

open OMA.S_arxiv_1912_00614

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H3 := by
  intro m C x hx
  let f : (Fin m → ℝ) → ℝ := fun y => ∑ e, y e
  have hf : Continuous f := continuous_finsetSum _ (fun e _ => continuous_apply e)
  have hPclosed : IsClosed (coveringPolyhedron C) := by
    have h1 : IsClosed {y : Fin m → ℝ | ∀ e, 0 ≤ y e} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have h2 : IsClosed {y : Fin m → ℝ | ∀ S ∈ C, (1 : ℝ) ≤ ∑ e ∈ S, y e} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_finsetSum _ fun e _ => continuous_apply e)
    exact h1.inter h2
  have hlinear : ∀ (a b : ℝ) (u v : Fin m → ℝ), f (a • u + b • v) = a * f u + b * f v := by
    intro a b u v
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hQ : IsCompact (coveringPolyhedron C ∩ {y | f y ≤ f x}) := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := fun _ => f x))
    · exact hPclosed.inter (isClosed_le hf continuous_const)
    · rintro y ⟨hyP, hyf⟩
      have hyf' : f y ≤ f x := hyf
      have hnn : ∀ e, 0 ≤ y e := hyP.1
      refine Set.mem_Icc.2 ⟨fun e => hnn e, fun e => ?_⟩
      have hle : y e ≤ f y :=
        Finset.single_le_sum (f := y) (fun i _ => hnn i) (Finset.mem_univ e)
      exact hle.trans hyf'
  obtain ⟨z, hzQ, hzmin⟩ := hQ.exists_isMinOn ⟨x, hx, (le_rfl : f x ≤ f x)⟩ hf.continuousOn
  have hzP : z ∈ coveringPolyhedron C := hzQ.1
  have hzx : f z ≤ f x := hzQ.2
  have hglob : ∀ w ∈ coveringPolyhedron C, f z ≤ f w := by
    intro w hw
    by_cases h : f w ≤ f x
    · exact isMinOn_iff.1 hzmin w ⟨hw, h⟩
    · push_neg at h
      exact hzx.trans h.le
  have hF : IsCompact (coveringPolyhedron C ∩ {y | f y = f z}) := by
    apply hQ.of_isClosed_subset (hPclosed.inter (isClosed_eq hf continuous_const))
    rintro y ⟨hyP, hyf⟩
    have hyf' : f y = f z := hyf
    have hyx : f y ≤ f x := by rw [hyf']; exact hzx
    exact ⟨hyP, hyx⟩
  have hFne : (coveringPolyhedron C ∩ {y | f y = f z}).Nonempty :=
    ⟨z, hzP, (rfl : f z = f z)⟩
  obtain ⟨y, hy⟩ := hF.extremePoints_nonempty hFne
  rw [mem_extremePoints] at hy
  obtain ⟨⟨hyP, hyf⟩, hyext⟩ := hy
  have hyf' : f y = f z := hyf
  refine ⟨y, ?_, ?_⟩
  · rw [mem_extremePoints]
    refine ⟨hyP, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
    have h1 := hglob x₁ hx₁
    have h2 := hglob x₂ hx₂
    have hsum : f y = a * f x₁ + b * f x₂ := by
      rw [← hxy]
      exact hlinear a b x₁ x₂
    have hzab : f z = (a + b) * f z := by rw [hab, one_mul]
    have key : a * (f x₁ - f z) + b * (f x₂ - f z) = 0 := by linarith
    have t1 : 0 ≤ a * (f x₁ - f z) := mul_nonneg ha.le (sub_nonneg.2 h1)
    have t2 : 0 ≤ b * (f x₂ - f z) := mul_nonneg hb.le (sub_nonneg.2 h2)
    have z1 : a * (f x₁ - f z) = 0 := by linarith
    have z2 : b * (f x₂ - f z) = 0 := by linarith
    have e1 : f x₁ = f z := by
      rcases mul_eq_zero.1 z1 with h | h
      · exact absurd h ha.ne'
      · linarith
    have e2 : f x₂ = f z := by
      rcases mul_eq_zero.1 z2 with h | h
      · exact absurd h hb.ne'
      · linarith
    have hx₁F : x₁ ∈ coveringPolyhedron C ∩ {y | f y = f z} := ⟨hx₁, e1⟩
    have hx₂F : x₂ ∈ coveringPolyhedron C ∩ {y | f y = f z} := ⟨hx₂, e2⟩
    exact hyext x₁ hx₁F x₂ hx₂F ⟨a, b, ha, hb, hab, hxy⟩
  · show f y ≤ f x
    rw [hyf']
    exact hzx
