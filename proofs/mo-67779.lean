import OMAStatements.S_mo_67779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n k hk hk2
    exact hp.dvd_choose_pow (by omega) (by omega)
  · intro p _ n
    rw [add_pow_char_pow, one_pow]
  · intro p n hp
    refine ⟨?_, fun x => ⟨(x, 0), rfl⟩, ?_⟩
    · rw [Nat.card_prod, Nat.card_zmod, two_mul, pow_add]
    · let e : RingHom.ker (RingHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) ≃ ZMod (p ^ n) :=
        { toFun := fun x => x.1.2
          invFun := fun y => ⟨(0, y), by simp [RingHom.mem_ker]⟩
          left_inv := fun x => by
            have h : x.1.1 = 0 := x.2
            exact Subtype.ext (Prod.ext h.symm rfl)
          right_inv := fun y => rfl }
      rw [Nat.card_congr e, Nat.card_zmod]
  · intro p _ ι s f C hC h
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h
