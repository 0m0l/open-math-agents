import OMAStatements.S_mo_238261
open OMA.S_mo_238261 EuclideanSpace

-- Counterexample: H = C^2 realised as (a, a+b, b) on 3 points; multipliers are diagonal,
-- so the projection onto the first coordinate commutes with them but is not a multiplier.
noncomputable def ι : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.pi ![projₗ 0, projₗ 0 + projₗ 1, projₗ 1]

theorem OMA.solution : type_of% @OMA.S_mo_238261.main :=
  ⟨fun X H _ _ _ ι hι T ⟨φ, hφ⟩ M ⟨ψ, hψ⟩ => by ext v; exact hι.1 <| by simp [hφ, hψ, mul_left_comm],
   fun h => by
    obtain ⟨φ, hφ⟩ := (h _ _ ι ⟨fun v w h => by ext i; fin_cases i; exacts [congrFun h 0, congrFun h 2], fun x => (continuous_apply x).comp ι.continuous_of_finiteDimensional⟩).le (fun M ⟨ψ, hψ⟩ => by simp [ι, funext_iff, Fin.forall_fin_succ] at hψ; ext v i; fin_cases i <;> simp [hψ, mul_comm] : (proj 0).smulRight (single 0 1) ∈ Set.centralizer (Mult _ _ ι))
    simpa [ι] using congrFun (hφ !₂[1, -1]) 1⟩
