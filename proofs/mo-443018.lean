import OMAStatements.S_mo_443018
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    refine ⟨fun f g h => AddMonoidHom.ext_nat h, fun x => ⟨multiplesHom M x, ?_⟩⟩
    simp
  · intro G _
    refine ⟨fun f g h => ?_, fun h => ⟨zmultiplesHom G (h 1), ?_⟩⟩
    · apply AddMonoidHom.ext_int
      have := DFunLike.congr_fun h 1
      simpa using this
    · apply AddMonoidHom.ext_nat
      simp
  · intro K _ f hf
    have hcz : CharZero K := by
      refine charZero_of_inj_zero (fun n hn => ?_)
      have h1 : f (n : ℤ) = f 0 := by rw [map_natCast, hn, map_zero]
      exact_mod_cast hf h1
    refine ⟨Rat.castHom K, RingHom.ext_int _ _, fun g _ => RingHom.ext_rat _ _⟩
  · intro n hn q
    refine ⟨q / n, ?_⟩
    rw [zsmul_eq_mul]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp
  · rintro H ⟨q, hq, hq0⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hq0, ?_⟩
    have h := H.nsmul_mem hq q.den
    rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num] at h
    exact h
