import OMAStatements.S_mo_316360

open OMA.S_mo_316360

namespace OMA.P_mo_316360

abbrev D := TrivSqZeroExt (ZMod 2) (ZMod 2)

def e : D := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1

lemma e_mul : e * e = 1 := by
  ext
  · simp [e]
  · simp [e]
    decide

def u : Dˣ := ⟨e, e, e_mul, e_mul⟩

lemma u_ne : u ≠ 1 := by
  intro h
  have h1 := congrArg (fun v : Dˣ => TrivSqZeroExt.snd (v : D)) h
  simp [u, e] at h1

end OMA.P_mo_316360

theorem OMA.solution : type_of% @OMA.S_mo_316360.main := by
  refine ⟨?_, ⟨OMA.P_mo_316360.u, ?_, OMA.P_mo_316360.u_ne⟩⟩
  · intro K _ _ g
    constructor
    · intro h
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      have h3 : ((g : K) - 1) ^ 2 = 0 := by linear_combination h + (1 - (g : K)) * h2
      have h4 : (g : K) - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      ext
      simpa [sub_eq_zero] using h4
    · rintro rfl
      simp
  · show OMA.P_mo_316360.e ^ 2 * 1 = 1
    rw [mul_one, sq]
    exact OMA.P_mo_316360.e_mul
