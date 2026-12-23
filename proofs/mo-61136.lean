import OMAStatements.S_mo_61136
import Mathlib

open OMA.S_mo_61136 exteriorPower

private lemma wedge_ne {d k : ℕ} {v : Fin k → Coord d} (hv : LinearIndependent ℝ v) :
    ιMulti ℝ k v ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_field k hv).ne_zero
    (Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding)
  rw [ιMulti_family, Equiv.symm_apply_apply] at h
  exact h

private lemma wedge_carrier {d k : ℕ} {v : Fin k → Coord d} (hv : LinearIndependent ℝ v) :
    carrier (ιMulti ℝ k v) = (Submodule.span ℝ (Set.range v) : Set (Coord d)) := by
  ext x
  let w : Fin (k + 1) → Coord d := Fin.cons x v
  have hw : ExteriorAlgebra.ιMulti ℝ (k + 1) w =
      ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ιMulti ℝ k v := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp [w, Matrix.vecTail]
  change ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ιMulti ℝ k v = 0 ↔
    x ∈ Submodule.span ℝ (Set.range v)
  rw [← hw]
  constructor
  · intro h
    by_contra hx
    exact wedge_ne (v := w) (linearIndependent_finCons.mpr ⟨hv, hx⟩) (Subtype.ext h)
  · intro hx
    exact (ExteriorAlgebra.ιMulti ℝ (k + 1)).map_linearDependent w
      (fun h => (linearIndependent_finCons.mp h).2 hx)

private lemma jet_deriv (u : Coord 2 → ℝ) (x : Coord 2) (hu : DifferentiableAt ℝ u x)
    (hp : ∀ i, DifferentiableAt ℝ (coordinateDeriv i u) x) (i : Fin 2) :
    fderiv ℝ (firstJet u) x (Pi.single i 1) =
      ![(Pi.single i 1 : Coord 2) 0, (Pi.single i 1 : Coord 2) 1, coordinateDeriv i u x,
        coordinateDeriv i (coordinateDeriv 0 u) x, coordinateDeriv i (coordinateDeriv 1 u) x] := by
  have h : DifferentiableAt ℝ (firstJet u) x := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 x).differentiableAt
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 x).differentiableAt
    · exact hu
    · exact hp 0
    · exact hp 1
  funext j
  have hj := DFunLike.congr_fun (fderiv_apply h j) (Pi.single i 1 : Coord 2)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hj
  rw [← hj]
  fin_cases j
  · exact DFunLike.congr_fun (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 x).fderiv
      (Pi.single i 1 : Coord 2)
  · exact DFunLike.congr_fun (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 x).fderiv
      (Pi.single i 1 : Coord 2)
  · rfl
  · rfl
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_61136.main := by
  constructor
  · intro d k P hP
    let b := Module.finBasisOfFinrankEq ℝ P hP
    let v : Fin k → Coord d := P.subtype ∘ b
    have hv : LinearIndependent ℝ v :=
      b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr P.subtype_injective)
    have hs : Submodule.span ℝ (Set.range v) = P := by
      rw [show Set.range v = P.subtype '' Set.range b from Set.range_comp _ _,
        ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine ⟨b, wedge_ne hv, ?_, ?_, ?_, ?_⟩
    · apply eq_span_singleton_of_mem_of_finrank_eq_one _ _ (wedge_ne hv)
      · unfold tangentLine
        rw [LinearMap.finrank_range_of_inj (map_injective_field P.subtype_injective),
          exteriorPower.finrank_eq, hP, Nat.choose_self]
      · exact ⟨ιMulti ℝ k b, map_apply_ιMulti P.subtype b⟩
    · exact (wedge_carrier hv).trans (congrArg (fun S : Submodule ℝ (Coord d) => (S : Set (Coord d))) hs)
    · intro j ω
      simp only [alternatingMapLinearEquiv_apply_ιMulti]
      constructor
      · intro h s _
        exact DFunLike.congr_fun h (b ∘ s)
      · intro h
        exact b.ext_alternating fun s hi => h s hi
    · intro ω
      rw [alternatingMapLinearEquiv_apply_ιMulti]
      exact ((ω.compLinearMap P.subtype).map_basis_eq_zero_iff b).symm
  · intro u x hu hp
    have hd := jet_deriv u x hu hp
    constructor
    · let F := alternatingMapToDual ℝ (Coord 5) 2 ![LinearMap.proj 0, LinearMap.proj 1]
      have hF : F (jetBivector u x) = 1 := by
        simp [F, jetBivector, Matrix.det_fin_two, hd, Pi.single_apply]
      intro hz
      rw [hz, map_zero] at hF
      exact zero_ne_one hF
    · simp [laplacePairing, jetBivector, Matrix.det_fin_two, hd, Pi.single_apply]
