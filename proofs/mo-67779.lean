import OMAStatements.S_mo_67779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n k hk hlt
    exact hp.dvd_choose_pow hk.ne' hlt.ne
  · intro p _ n
    rw [add_pow_char_pow, one_pow]
  · intro p n hp
    haveI : NeZero (p ^ n) := ⟨(pow_pos (by omega : 0 < p) n).ne'⟩
    have hcard_prod : Nat.card (ZMod (p ^ n) × ZMod (p ^ n)) = p ^ (2 * n) := by
      rw [Nat.card_prod, Nat.card_zmod, ← pow_add, two_mul]
    have hsurj : Function.Surjective (Prod.fst : ZMod (p ^ n) × ZMod (p ^ n) → ZMod (p ^ n)) :=
      fun x ↦ ⟨(x, 0), rfl⟩
    let e : RingHom.ker (RingHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) ≃ ZMod (p ^ n) :=
      { toFun := fun x ↦ x.1.2
        invFun := fun y ↦ ⟨(0, y), rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext (Prod.ext (by exact Eq.symm (by simpa using hxy)) rfl)
        right_inv := fun _ ↦ rfl }
    have hcard_ker : Nat.card (RingHom.ker (RingHom.fst (ZMod (p ^ n)) (ZMod (p ^ n)))) = p ^ n := by
      rw [Nat.card_congr e, Nat.card_zmod]
    exact ⟨hcard_prod, hsurj, hcard_ker⟩
  · intro p _ ι s f C hC hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hC
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (PadicInt.nonarchimedean (f a) (∑ i ∈ t, f i))
        (max_le (hf a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
