import OMAStatements.S_mo_500456
import Mathlib

-- Problem: mo-500456
-- Upstream: https://mathoverflow.net/questions/500456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_500456

open OMA.S_mo_500456

section

variable {R : Type} [CommRing R] (I : Ideal R)
  {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Level map, linear in the first variable. -/
def lvlA (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    M →ₗ[R] (AdicQuot R I N n →ₗ[R] AdicQuot R I P n) where
  toFun m := Submodule.mapQ _ _ (B m) (Submodule.smul_top_le_comap_smul_top (I ^ n) (B m))
  map_add' a b := by
    ext y
    simp
  map_smul' r a := by
    ext y
    simp

theorem lvlA_mk (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) (a : M) (b : N) :
    lvlA I B n a (Submodule.Quotient.mk b) = Submodule.Quotient.mk (B a b) := rfl

theorem lvlA_ker (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    I ^ n • (⊤ : Submodule R M) ≤ LinearMap.ker (lvlA I B n) := by
  rw [Submodule.smul_le]
  intro r hr x _
  rw [LinearMap.mem_ker]
  ext y
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, lvlA_mk,
    LinearMap.zero_apply, map_smul, LinearMap.smul_apply]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr trivial

/-- Level map on quotients. -/
def lvl (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    AdicQuot R I M n →ₗ[R] AdicQuot R I N n →ₗ[R] AdicQuot R I P n :=
  Submodule.liftQ _ (lvlA I B n) (lvlA_ker I B n)

theorem lvl_mk (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) (a : M) (b : N) :
    lvl I B n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (B a b) := rfl

theorem lvl_trans (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) (x : AdicQuot R I M (n + 1))
    (y : AdicQuot R I N (n + 1)) :
    adicTransition I n (lvl I B (n + 1) x y) =
      lvl I B n (adicTransition I n x) (adicTransition I n y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

/-- Completed bilinear map as a function. -/
def cmpF (B : M →ₗ[R] N →ₗ[R] P) (x : AdicCompletion R I M) (y : AdicCompletion R I N) :
    AdicCompletion R I P :=
  ⟨fun n => lvl I B n (x.1 n) (y.1 n), fun n => by
    show adicTransition I n (lvl I B (n + 1) (x.1 (n + 1)) (y.1 (n + 1))) = _
    rw [lvl_trans, x.2 n, y.2 n]⟩

theorem cmpF_apply (B : M →ₗ[R] N →ₗ[R] P) (x : AdicCompletion R I M)
    (y : AdicCompletion R I N) (n : ℕ) :
    (cmpF I B x y).1 n = lvl I B n (x.1 n) (y.1 n) := rfl

/-- Completed bilinear map. -/
def cmp (B : M →ₗ[R] N →ₗ[R] P) :
    AdicCompletion R I M →ₗ[R] AdicCompletion R I N →ₗ[R] AdicCompletion R I P :=
  LinearMap.mk₂ R (cmpF I B)
    (fun a b c => by
      apply Subtype.ext
      funext n
      simp [cmpF_apply])
    (fun r a b => by
      apply Subtype.ext
      funext n
      simp [cmpF_apply])
    (fun a b c => by
      apply Subtype.ext
      funext n
      simp [cmpF_apply])
    (fun r a b => by
      apply Subtype.ext
      funext n
      simp [cmpF_apply])

theorem cmp_apply (B : M →ₗ[R] N →ₗ[R] P) (x : AdicCompletion R I M)
    (y : AdicCompletion R I N) (n : ℕ) :
    (cmp I B x y).1 n = lvl I B n (x.1 n) (y.1 n) := rfl

end

end OMA.P_mo_500456

theorem OMA.solution : type_of% @OMA.S_mo_500456.main := by
  intro R _ I C
  refine ⟨fun X => OMA.S_mo_500456.toAdicCompletion I (C.id X),
    fun {X Y Z} => OMA.P_mo_500456.cmp I (C.comp (X := X) (Y := Y) (Z := Z)), ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    apply Subtype.ext
    funext n
    rw [OMA.P_mo_500456.cmp_apply]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha]
    exact congrArg Submodule.Quotient.mk (C.comp_id a)
  · intro X Y f
    apply Subtype.ext
    funext n
    rw [OMA.P_mo_500456.cmp_apply]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha]
    exact congrArg Submodule.Quotient.mk (C.id_comp a)
  · intro W X Y Z h g f
    apply Subtype.ext
    funext n
    rw [OMA.P_mo_500456.cmp_apply, OMA.P_mo_500456.cmp_apply,
      OMA.P_mo_500456.cmp_apply, OMA.P_mo_500456.cmp_apply]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (h.1 n)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (g.1 n)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha, ← hb, ← hc]
    exact congrArg Submodule.Quotient.mk (C.comp_assoc a b c)
  · intro X
    rfl
  · intro X Y Z g f
    rfl
