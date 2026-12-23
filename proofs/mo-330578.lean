import OMAStatements.S_mo_330578
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_330578 Filter

private noncomputable def size (p : Plane) : ℝ := |p.1| + |p.2-p.1^2|

private theorem shrink (p : Plane) (t : ℝ) :
    size (orbit t p) = Real.exp (-t) * size p := by
  simp only [size, orbit, add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos _), mul_add]

private theorem invariantLine (K : Set Plane) (hc : IsCompact K)
    (hi : ∀ t : ℝ, 0 ≤ t → orbit t '' K = K) : K ⊆ M := by
  intro p hp
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn ⟨p,hp⟩ (f := size) (by unfold size; fun_prop)
  have pre : z ∈ orbit 1 '' K := by rwa [hi 1 zero_le_one]
  obtain ⟨w, hw, eq⟩ := pre
  have hh : size z = Real.exp (-1) * size w := by rw [← eq, shrink]
  have e0 := Real.exp_pos (-1)
  have e1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have zw := hmax hw
  have zp := hmax hp
  have z0 : size z ≤ 0 := by
    by_contra! pos
    have := mul_le_mul_of_nonneg_left zw e0.le
    nlinarith [mul_pos (sub_pos.mpr e1) pos]
  have h : |p.1| + |p.2-p.1^2| ≤ 0 := zp.trans z0
  have hx : |p.1| = 0 := by linarith [abs_nonneg p.1, abs_nonneg (p.2-p.1^2)]
  have hy : |p.2-p.1^2| = 0 := by linarith [abs_nonneg (p.2-p.1^2)]
  simpa [M, abs_eq_zero.mp hx] using abs_eq_zero.mp hy

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, ?_, ?_, rfl, ?_, invariantLine, ?_⟩
  · rintro ⟨x,y⟩
    simp [orbit]
  · intro p t
    have e := (hasDerivAt_id t).neg.exp
    have a := e.mul_const p.1
    have d := a.prodMk ((e.mul_const (p.2-p.1^2)).add (a.pow 2))
    convert d using 1 <;> ext <;> dsimp [field, orbit] <;> ring
  · intro p
    have e := Real.tendsto_exp_neg_atTop_nhds_zero
    have a := e.mul_const p.1
    simpa [orbit] using a.prodMk_nhds ((e.mul_const (p.2-p.1^2)).add (a.pow 2))
  · rintro ⟨x,y⟩ eq
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    change -x = 0 at hx
    change -y-x^2 = 0 at hy
    change y = 0
    rw [neg_eq_zero.mp hx] at hy
    linarith
  · rintro ⟨decode,init,evolve,range,reproduce⟩
    have h := range (evolve 1 (init (1,0)))
    rw [reproduce (1,0) rfl 1 zero_le_one] at h
    change Real.exp (-1) * (0-1^2) + (Real.exp (-1) * 1)^2 = 0 at h
    have e0 := Real.exp_pos (-1)
    have e1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [mul_pos e0 (sub_pos.mpr e1)]
