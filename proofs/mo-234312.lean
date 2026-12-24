import OMAStatements.S_mo_234312
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_234312 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_234312.main := by
  intro V _ _ E M W A B k η L b gb stable quad en mass curv mixed
  let Q := second E M W
  have lim : Tendsto (fun n => Q (η n) (η n)) atTop (𝓝 (4*(A-Real.pi*k))) := by
    rw [show 4*(A-Real.pi*k) = 0+2*A-B by linarith]
    exact (en.add (mass.const_mul 2)).sub curv
  have lower : Real.pi*k ≤ A := by
    have h := ge_of_tendsto lim (Eventually.of_forall fun n => stable (η n))
    linarith
  have defect (f : V) : (L f)^2 ≤ 4*(A-Real.pi*k)*Q f f := by
    have pos (s t : ℝ) :
        0 ≤ s^2*(4*(A-Real.pi*k)) + 2*s*t*L f + t^2*Q f f := by
      have l := ((lim.const_mul (s^2)).add ((mixed f).const_mul (2*s*t))).add
        (tendsto_const_nhds (x := t^2*Q f f))
      apply ge_of_tendsto l
      apply Eventually.of_forall
      intro n
      rw [← quad]
      exact stable _
    rcases lower.eq_or_lt with h|h
    · by_cases z : L f = 0
      · rw [z,h]; simp
      have bad := pos (-(Q f f+1)/(2*L f)) 1
      rw [h, sub_self, mul_zero, mul_zero, zero_add] at bad
      have cancel : 2 * (-(Q f f+1)/(2*L f)) * 1 * L f = -(Q f f+1) := by
        field_simp
      rw [cancel] at bad
      linarith
    · have nz : 0 < 4*(A-Real.pi*k) := mul_pos (by norm_num) (sub_pos.mpr h)
      apply le_of_mul_le_mul_left _ nz
      nlinarith only [pos (-(L f)) (4*(A-Real.pi*k))]
  refine ⟨lower, by linarith, defect, ?_⟩
  rintro ⟨f,hf⟩
  apply lt_of_le_of_ne lower
  intro h
  have d := defect f
  rw [h, sub_self, mul_zero, zero_mul] at d
  exact (not_lt_of_ge d) (sq_pos_of_ne_zero hf)
