import OMAStatements.S_arxiv_1912_08783
import Mathlib
open Coalgebra HopfAlgebra WithConv
namespace OMA
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
private lemma aux (z : H) (f g : WithConv (H →ₗ[k] H)) :
    toConv ((LinearMap.mulLeft k z).comp f.ofConv) * g = toConv ((LinearMap.mulLeft k z).comp (f*g).ofConv) := by
  apply WithConv.ext
  ext h
  simp only [LinearMap.convMul_apply, LinearMap.comp_apply]
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_assoc]
  | add a b ha hb => simp [ha, hb, mul_add] 
end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let I := toConv (LinearMap.id : H →ₗ[k] H)
  let S := toConv (antipode k : H →ₗ[k] H)
  let C := toConv ((LinearMap.mulLeft k z).comp (1 : WithConv (H →ₗ[k] H)).ofConv)
  have hs : S * I = 1 := by simp [S,I]
  have hi : I * S = 1 := by simp [S,I]
  have hc : C * I = toConv (LinearMap.mulLeft k z) := by simpa [C,I] using OMA.aux z (1 : WithConv (H →ₗ[k] H)) I
  have he : ∀ h : H, C h = counit (R := k) h • z := by intro h; simp [C, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hz
    have e : toConv (LinearMap.mulRight k z) * S = C := by ext h; exact (hz h).trans (he h).symm
    have eq := congrArg (· * I) e
    rw [mul_assoc, hs, mul_one, hc] at eq
    apply Set.mem_center_iff.mpr
    constructor <;> intros <;> first | exact congrArg (fun f : WithConv (H →ₗ[k] H) => f _) eq.symm | simp [mul_assoc] 
  · intro hz h
    have eq : LinearMap.mulRight k z = LinearMap.mulLeft k z := by ext a; exact ((Set.mem_center_iff.mp hz).comm a).eq.symm
    change (toConv (LinearMap.mulRight k z) * S) h = _
    rw [eq, ← hc, mul_assoc, hi, mul_one, he]
