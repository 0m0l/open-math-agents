import OMAStatements.S_mo_422613
import Mathlib

-- Problem: mo-422613
-- Upstream: https://mathoverflow.net/questions/422613
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  classical
  intro D L _ _ _ j ρ hρ hs U V T W Z _ _ _ _ _ _ _ _ _ _
    up down incl inclT ambientDown hi hiT hchain hcomm hfin x hx a ha hmem
  choose v hv using hmem
  have vk (b : OMA.S_mo_422613.Crossed D) : v b ∈ LinearMap.ker down := by
    rw [LinearMap.mem_ker]
    apply hiT
    rw [← hcomm, hv, map_smul, hx, smul_zero, map_zero]
  let f : OMA.S_mo_422613.Crossed D →ₗ[D] LinearMap.ker down :=
    { toFun := fun b => ⟨v b, vk b⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        change v (b + c) = v b + v c
        apply hi
        rw [map_add, hv, hv, hv, add_mul, map_add, add_smul]
      map_smul' := by
        intro s b
        apply Subtype.ext
        change v (s • b) = s • v b
        apply hi
        rw [map_smulₛₗ, hv, hv, smul_mul_assoc, hs, mul_smul] }
  let P := LinearMap.range (up.codRestrict (LinearMap.ker down)
    (fun y => LinearMap.congr_fun hchain y))
  let g := P.mkQ.comp f
  have hn : ¬ Function.Injective g := by
    intro hg
    have : Module.Finite D (OMA.S_mo_422613.Crossed D) :=
      Module.Finite.of_injective g hg
    exact Module.not_finite_of_infinite_basis
      (SkewMonoidAlgebra.basisSingleOne (k := D) (G := Multiplicative ℤ)) inferInstance
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hb' : f b ∈ P := by
    have he := LinearMap.mem_ker.mp hb
    change P.mkQ (f b) = 0 at he
    exact (Submodule.Quotient.mk_eq_zero P).mp he
  obtain ⟨y, hy⟩ := hb'
  refine ⟨b, hb0, y, ?_⟩
  have he : up y = v b := congrArg Subtype.val hy
  rw [he, hv]
