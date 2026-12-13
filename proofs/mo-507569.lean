import OMAStatements.S_mo_507569
import Mathlib
open OMA.S_mo_507569
theorem OMA.solution : type_of% @OMA.S_mo_507569.main := by
  intro p ℓ n _ _ _ _ hp
  have : NeZero (n : AlgebraicClosure (ZMod p)) := .of_not_dvd _ hp
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) n
  refine ⟨.ofBijective (fun i => ⟨z ^ i.1, by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]⟩) ⟨fun i j h => Fin.ext (hz.pow_inj i.2 j.2 (congrArg Subtype.val h)), fun x => let ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one x.2; ⟨⟨i, hi⟩, Subtype.ext he⟩⟩, fun f i => congrArg f (Subtype.ext ?_)⟩
  show (z ^ i.1) ^ p = z ^ (i.1 * p % n)
  rw [← pow_mul]
  simpa only [← hz.eq_orderOf] using (pow_mod_orderOf z _).symm
