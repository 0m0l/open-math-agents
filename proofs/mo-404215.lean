import OMAStatements.S_mo_404215
import Mathlib.GroupTheory.GroupAction.ConjAct

open OMA.S_mo_404215

theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  intro G _ N _ h
  have hn : (innSubgroup N).Normal := by
    constructor
    rintro _ ⟨x, rfl⟩ f
    refine ⟨f x, ?_⟩
    ext y
    simp [MulAut.mul_apply, MulAut.conj_apply]
  refine ⟨hn, ?_⟩
  intro a b ha hb
  have hs := Subgroup.sq_mem_of_index_two h a
  have hd : a⁻¹ * b ∈ N := by
    simp [Subgroup.mul_mem_iff_of_index_two h, ha, hb]
  let F : G →* MulAut N ⧸ innSubgroup N :=
    (QuotientGroup.mk' (innSubgroup N)).comp MulAut.conjNormal
  have ker : ∀ x ∈ N, F x = 1 := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := innSubgroup N) (MulAut.conjNormal x)).2
    refine ⟨⟨x, hx⟩, ?_⟩
    ext y
    simp [MulAut.conj_apply, MulAut.conjNormal_apply]
  have eq (x : G) : conjOn N x = MulAut.conjNormal x := by
    ext y
    exact (MulAut.conjNormal_apply x y).symm
  rw [eq a, eq b]
  refine ⟨hs, hd, ?_, ?_⟩
  · change F a = F b
    have e := ker _ hd
    rwa [map_mul, map_inv, inv_mul_eq_one] at e
  · change F a ^ 2 = 1
    rw [← map_pow]
    exact ker _ hs
