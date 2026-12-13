import OMAStatements.S_arxiv_2101_04517
import Mathlib

open OMA.S_arxiv_2101_04517 in
theorem OMA.aux_dir {V E : Type*} (src dst : E → V) (gain : E → ℚ) (potential : V → ℚ)
    (S : Set (Option E))
    (h : LinearIndepOn ℚ
        (liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))) S) :
    LinearIndepOn ℚ (liftNormal src dst gain) S := by
  let φ : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
    { toFun := fun x o => x o - (Option.elim o 0 potential) * x none
      map_add' := by
        intro x y; funext o; simp only [Pi.add_apply]; ring
      map_smul' := by
        intro c x; funext o; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have key : (liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))) =
      (φ.dualMap) ∘ (liftNormal src dst gain) := by
    funext o
    apply LinearMap.ext
    intro x
    cases o with
    | none =>
      simp [liftNormal, liftCoordinate, φ, LinearMap.dualMap_apply]
    | some e =>
      simp [liftNormal, liftCoordinate, φ, LinearMap.dualMap_apply]
      ring
  rw [key] at h
  exact LinearIndependent.of_comp _ h

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  constructor
  · intro h
    apply OMA.aux_dir src dst _ (fun v => -potential v) S
    convert h using 3
    ring
  · intro h
    exact OMA.aux_dir src dst gain potential S h
