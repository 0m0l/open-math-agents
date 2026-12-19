import OMAStatements.S_mo_484101
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_484101

namespace OMA.P_mo_484101

lemma ode (a s : ℝ) (φ : ℝ → ℂ) (hc : Continuous φ)
    (h : ∀ t : ℝ, s ≤ t → φ t - φ s = -(a : ℂ) * ∫ r in s..t, φ r)
    (t : ℝ) (ht : s ≤ t) :
    φ t = φ s * Complex.exp (-((a * (t - s) : ℝ) : ℂ)) := by
  have hφ : ∀ x ∈ Set.Ici s, HasDerivWithinAt φ (-(a : ℂ) * φ x) (Set.Ici s) x := by
    intro x hx
    have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine ((hi.const_mul (-(a : ℂ))).const_add (φ s)).hasDerivWithinAt.congr_of_mem ?_ hx
    intro y hy
    exact eq_add_of_sub_eq (h y hy) |>.trans (add_comm _ _)
  let e : ℝ → ℂ := fun x => Complex.exp ((a * (x - s) : ℝ) : ℂ)
  have he : ∀ x, HasDerivAt e (e x * (a : ℂ)) x := by
    intro x
    have hd : HasDerivAt (fun y : ℝ => a * (y - s)) a x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const s).const_mul a
    exact hd.ofReal_comp.cexp
  have hp : ∀ x ∈ Set.Ici s,
      HasDerivWithinAt (fun y => φ y * e y) 0 (Set.Ici s) x := by
    intro x hx
    refine ((hφ x hx).mul (he x).hasDerivWithinAt).congr_deriv ?_
    ring
  have hn := (convex_Ici s).norm_image_sub_le_of_norm_hasDerivWithin_le hp
    (C := 0) (fun _ _ => by simp) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
  have hh : φ t * e t = φ s * e s := by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hn))
  have hs : e s = 1 := by simp [e]
  rw [hs, mul_one] at hh
  calc
    φ t = (φ t * e t) * Complex.exp (-((a * (t - s) : ℝ) : ℂ)) := by
      rw [mul_assoc, show e t * Complex.exp (-((a * (t - s) : ℝ) : ℂ)) = 1 by
        dsimp [e]
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero], mul_one]
    _ = _ := by rw [hh]

lemma recurrence (m : ℕ) (f : Fin m → ℂ) (Φ : Fin (m + 1) → ℂ)
    (h₀ : Φ 0 = 1) (h : ∀ k, Φ k.succ = Φ k.castSucc * f k) :
    Φ (Fin.last m) = ∏ k, f k := by
  induction m with
  | zero => simpa [Fin.prod_univ_zero] using h₀
  | succ m ih =>
    have hprev := ih (fun k => f k.castSucc) (fun k => Φ k.castSucc) (by simpa using h₀)
      (fun k => by simpa only [Fin.succ_castSucc] using h k.castSucc)
    rw [Fin.prod_univ_castSucc, ← hprev, ← h (Fin.last m), Fin.succ_last]

end OMA.P_mo_484101

theorem OMA.solution : type_of% @OMA.S_mo_484101.main := by
  constructor
  · intro ξ
    exact OMA.P_mo_484101.ode (ξ ^ 2 / 2)
  · intro m times ξ Φ h₀ h
    exact OMA.P_mo_484101.recurrence m
      (fun k => Complex.exp (-((ξ k ^ 2 / 2 * (times k.succ - times k.castSucc) : ℝ) : ℂ))) Φ h₀ h
