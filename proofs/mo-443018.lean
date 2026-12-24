import OMAStatements.S_mo_443018
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    exact (multiplesHom M).symm.bijective
  · intro G _
    constructor
    · intro f g h
      apply AddMonoidHom.ext_int
      exact DFunLike.congr_fun h 1
    · intro f
      refine ⟨zmultiplesHom G (f 1), AddMonoidHom.ext_nat ?_⟩
      exact (zmultiplesHom G).left_inv (f 1)
  · intro K _ f hf
    letI : CharZero K := ⟨by
      intro m n h
      apply Int.ofNat_injective
      apply hf
      simpa using h⟩
    exact ⟨Rat.castHom K, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  · intro n hn q
    refine ⟨q / (n : ℚ), ?_⟩
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
  · rintro H ⟨q, hq, hn⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hn, ?_⟩
    have h := H.nsmul_mem hq q.den
    rw [nsmul_eq_mul, mul_comm, ← (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den] at h
    exact h
