-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2203_12077

namespace OMA.Work

open OMA.S_arxiv_2203_12077

theorem bool_univ : (Finset.univ : Finset Bool) = {false, true} := by
  decide

theorem weight_unshifted (c x y z t : Bool) :
    weight (fun _ ↦ false) (c, x, y, z, t) =
      (if x || y || z || t then 8 else if c then 16 else 0) := by
  cases c <;> cases x <;> cases y <;> cases z <;> cases t <;>
    decide

theorem weight_plane (c x y z t : Bool) :
    weight plane₁ (c, x, y, z, t) =
      (if x || y then 8 else if c ^^ (z || t) then 12 else 4) := by
  cases c <;> cases x <;> cases y <;> cases z <;> cases t <;>
    decide

theorem weight_two_planes (c x y z t : Bool) :
    weight (fun p ↦ plane₁ p ^^ plane₂ p) (c, x, y, z, t) =
      (if c ^^ ((x || y) ^^ (z || t)) then 10 else 6) := by
  cases c <;> cases x <;> cases y <;> cases z <;> cases t <;>
    decide

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  constructor <;>
    simp [OMA.S_arxiv_2203_12077.thetaOfTranslate,
      Fintype.sum_prod_type, OMA.Work.bool_univ,
      OMA.Work.weight_unshifted, OMA.Work.weight_plane,
      OMA.Work.weight_two_planes] <;>
    ring
