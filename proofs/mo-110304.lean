import OMAStatements.S_mo_110304
import Mathlib

open OMA.S_mo_110304

namespace MO110304

private def a (s : ℝ) := s + s^2
private def k (s : ℝ) := 1 + 2*s
private noncomputable def T (s : ℝ) : V := ![Real.cos (a s), Real.sin (a s), 0]
private noncomputable def N (s : ℝ) : V := ![-Real.sin (a s), Real.cos (a s), 0]
private def B (_ : ℝ) : V := ![0,0,1]

private theorem frame : Frenet (1/4) T N B k (fun _ => 0) := by
  intro s hs
  have trig := Real.sin_sq_add_cos_sq (a s)
  have h0 := hs.1
  have d : HasDerivAt a (k s) s := by
    unfold a k
    have h := (hasDerivAt_id s).add ((hasDerivAt_id s).pow 2)
    simpa [Pi.add_def, Pi.pow_def, id_eq] using h
  refine ⟨by dsimp [k]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dot,T,Fin.sum_univ_succ]; nlinarith
  · simp [dot,N,Fin.sum_univ_succ]; nlinarith
  · simp [dot,T,N,Fin.sum_univ_succ]; ring
  · funext i; fin_cases i <;> simp [cross,B,T,N] <;> nlinarith
  · intro i
    fin_cases i
    · simpa [T,N,B,mul_comm,Pi.neg_def] using
        And.intro d.cos (And.intro d.sin.neg (hasDerivAt_const s (0:ℝ)))
    · simpa [T,N,B,mul_comm] using
        And.intro d.sin (And.intro d.cos (hasDerivAt_const s (0:ℝ)))
    · simpa [T,N,B] using And.intro (hasDerivAt_const s (0:ℝ))
        (And.intro (hasDerivAt_const s (0:ℝ)) (hasDerivAt_const s (1:ℝ)))

private theorem nonzero : chord (1/4) T ≠ 0 := by
  intro hz
  have hp (x : ℝ) (hx : x ∈ Set.Ioc 0 (1 / 4 : ℝ)) : 0 < Real.cos (a x) := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := hx.1
    have h2 := hx.2
    have hpi := Real.pi_gt_three
    constructor <;> dsimp [a] <;> nlinarith [mul_self_nonneg x, mul_nonneg h1.le (sub_nonneg.mpr h2)]
  have hi : 0 < ∫ s in (0 : ℝ)..1/4, Real.cos (a s) := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ (fun x hx => (hp x hx).le) ?_
    · unfold a; fun_prop
    · exact ⟨1/8, ⟨by norm_num, by norm_num⟩, hp _ ⟨by norm_num, by norm_num⟩⟩
  have h := congrFun hz 0
  simpa [chord,T] using (ne_of_gt hi) (by simpa [chord,T] using h)

end MO110304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro H
  obtain ⟨_, hc⟩ := H (1/4) MO110304.T MO110304.N MO110304.B MO110304.k
    (fun _ => 0) (by norm_num) MO110304.frame
    (by intro x hx y hy h; dsimp [MO110304.k]; linarith)
    (by intro x hx y hy h; rfl) MO110304.nonzero
  have h := (hc rfl (1/4) ⟨by norm_num, by norm_num⟩).1
  norm_num [MO110304.k] at h
