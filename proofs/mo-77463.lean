import OMAStatements.S_mo_77463

open OMA.S_mo_77463

open scoped BigOperators

namespace OMA.P_mo_77463

lemma conv_dft {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (u : ZMod n) :
    ZMod.dft (fun t => ∑ x : ZMod n, f x * g (t - x)) u =
      ZMod.dft f u * ZMod.dft g u := by
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  change (ZMod.stdAddChar (-(x * u)) * f x) *
      (ZMod.stdAddChar (-(y * u)) * g y) =
    ZMod.stdAddChar (-((x + y) * u)) * (f x * g (x + y - x))
  rw [add_mul, neg_add, AddChar.map_add_eq_mul]
  have h : x + y - x = y := by abel
  rw [h]
  ring

end OMA.P_mo_77463

theorem OMA.solution : type_of% @OMA.S_mo_77463.main := by
  intro n r s hn a b
  constructor
  · funext ij uv
    change ZMod.dft (fun x => ZMod.dft (fun y => a ij.1 x * b ij.2 y) uv.2) uv.1 =
      ZMod.dft (a ij.1) uv.1 * ZMod.dft (b ij.2) uv.2
    simp only [ZMod.dft_const_mul, ZMod.dft_mul_const]
  · funext ij u
    exact OMA.P_mo_77463.conv_dft (a ij.1) (b ij.2) u
