import OMAStatements.S_mo_202688
import Mathlib

-- Problem: mo-202688
-- Upstream: https://mathoverflow.net/questions/202688
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_202688

theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k inst
  have coord (z : DualNumber k) : mulEps k z = ⟨0, z.fst⟩ := by
    change DualNumber.eps * z = _
    apply TrivSqZeroExt.ext <;> simp
  have ker (z : DualNumber k) : mulEps k z = 0 ↔ z.fst = 0 := by
    rw [coord]
    exact ⟨fun h => congrArg TrivSqZeroExt.snd h, fun h => by rw [h]; rfl⟩
  have ran (z : DualNumber k) : z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 := by
    constructor
    · rintro ⟨w, rfl⟩
      rw [coord]
      rfl
    · intro h
      refine ⟨⟨z.snd, 0⟩, (coord _).trans ?_⟩
      exact TrivSqZeroExt.ext h.symm rfl
  have kill (x : TrivialMod k) : (DualNumber.eps : DualNumber k) • x = 0 :=
    congrArg TrivialMod.mk (zero_mul x.val)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.ext fun z => (ran z).trans (ker z).symm
  · apply Submodule.ext
    intro z
    rw [ran, LinearMap.mem_ker]
    exact ⟨fun h => congrArg TrivialMod.mk h, fun h => congrArg TrivialMod.val h⟩
  · exact fun x => ⟨⟨x.val, 0⟩, rfl⟩
  · intro f
    apply LinearMap.ext
    intro z
    change f ((DualNumber.eps : DualNumber k) • z) = 0
    rw [map_smul, kill]
  · refine ⟨{ toFun := fun f => (f 1).val
              invFun := fun a => {
                toFun := fun z => z • (⟨a⟩ : TrivialMod k)
                map_add' := fun x y => add_smul x y _
                map_smul' := fun r x => mul_smul r x _ }
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro f
      apply LinearMap.ext
      intro z
      change z • f 1 = f z
      rw [← map_smul, smul_eq_mul, mul_one]
    · intro a
      exact one_mul a
  · rintro ⟨s, hs⟩
    let x : TrivialMod k := ⟨1⟩
    have hz : mulEps k (s x) = 0 := by
      change (DualNumber.eps : DualNumber k) • s x = 0
      rw [← map_smul, kill, map_zero]
    have ho : (s x).fst = 1 := congrArg TrivialMod.val (hs x)
    exact one_ne_zero (ho.symm.trans ((ker _).mp hz))
