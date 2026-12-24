import OMAStatements.S_mo_446089
import Mathlib

-- Problem: mo-446089
-- Upstream: https://mathoverflow.net/questions/446089
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      apply Prod.ext
      · rfl
      · funext i
        simp only [OMA.S_mo_446089.pushShear, OMA.S_mo_446089.bundleAdd]
        ring
    · intro x
      apply Prod.ext
      · rfl
      · funext i
        simp only [OMA.S_mo_446089.pushShear]
        ring
    · intro x
      apply Prod.ext
      · rfl
      · funext i
        simp only [OMA.S_mo_446089.pushShear]
        ring
    · apply Prod.ext
      · rfl
      · funext i
        simp only [OMA.S_mo_446089.pushShear, OMA.S_mo_446089.trivVerticalEuler]
        ring
  · intro g hg
    refine ⟨fun _ => 1, ?_⟩
    intro heq
    let i : Fin (2 * g) := ⟨0, by omega⟩
    have hi := congrArg (fun x : OMA.S_mo_446089.BundleHom g => x.2 i) heq
    change 0 + (2 - 2 * (g : Int)) * (-1) = 0 at hi
    omega
  · intro G _ H _ M k v hk
    constructor
    · intro g h
      have hsub : M.act g (M.act h v - v) = M.act g (M.act h v) - M.act g v := by
        apply eq_sub_of_add_eq
        rw [← M.act_add, sub_add_cancel]
      dsimp only
      rw [hk g h, M.act_mul, M.act_add, hsub]
      abel
    · intro h
      exact ⟨v, by abel⟩
  · intro G _ H _ M k h htriv hne
    rintro ⟨v, hv⟩
    exact hne (by rw [hv h, htriv v, sub_self])
  · intro g γ
    refine ⟨fun i => (1 - (g : Int)) * γ i, ?_⟩
    intro i
    dsimp
    ring
